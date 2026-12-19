import SmallCharacteristic
import Countercheck

/-! Every name in the TYPE of the following theorem comes from Lean's
standard library. No project-specific type, predicate or operation occurs
there, including those from the audit supplement. -/
namespace Independent

theorem explicit_two :
    ∃ (A : Type) (z : A) (add br : A → A → A) (P : A → A) (smul : Fin 2 → A → A),
      (∀ x y w, add (add x y) w = add x (add y w)) ∧
      (∀ x y, add x y = add y x) ∧
      (∀ x, add x z = x) ∧
      (∀ x, add x x = z) ∧
      (∀ x, smul 0 x = z) ∧
      (∀ a, smul a z = z) ∧
      (∀ x, smul 1 x = x) ∧
      (∀ a b x, smul (a*b) x = smul a (smul b x)) ∧
      (∀ a b x, smul (a+b) x = add (smul a x) (smul b x)) ∧
      (∀ a x y, smul a (add x y) = add (smul a x) (smul a y)) ∧
      (∀ x y w, br (add x y) w = add (br x w) (br y w)) ∧
      (∀ x y w, br x (add y w) = add (br x y) (br x w)) ∧
      (∀ a x y, br (smul a x) y = smul a (br x y)) ∧
      (∀ a x y, br x (smul a y) = smul a (br x y)) ∧
      (∀ x, br x x = z) ∧
      (∀ x y w, add (add (br x (br y w)) (br y (br w x))) (br w (br x y)) = z) ∧
      (∀ x y, br (P x) y = br x (br x y)) ∧
      (∀ a x, P (smul a x) = smul (a*a) (P x)) ∧
      (∀ x y, P (add x y) = add (add (P x) (P y)) (br x y)) ∧
      (∀ x, ∃ k : Nat, 0 < k ∧ Nat.repeat P k x = x) ∧
      (∀ x, P x = x → x = z) ∧
      (∃ x y, br x y ≠ z) := by
  obtain ⟨A,L,S,r,per,fix,⟨x,y,ne,_⟩,_⟩ := Independent.two.2.1
  refine ⟨A,L.zero,L.add,L.bracket,L.P,S,r.addAssoc,r.addComm,r.addZero,?_,r.scaleZero,
    r.zeroVector,r.scaleOne,r.scaleMul,r.scalarAdd,r.vectorAdd,r.leftAdd,r.rightAdd,
    r.leftScale,r.rightScale,r.alt,r.jacobi,?_,?_,r.powerAddTwo,per,fix,⟨x,y,ne⟩⟩
  · intro u
    have hu := r.scalarAdd 1 1 u
    change S 0 u = L.add (S 1 u) (S 1 u) at hu
    have one : S 1 u = u := r.scaleOne u
    rw [one] at hu
    exact hu.symm.trans (r.scaleZero _)
  · intro u v
    exact congrFun (r.adjoint u) v
  · intro a u
    have ha : Textbook.pow (n:=2) (by decide) a 2 = a*a := by
      change ((1 : Fin 2)*a)*a = a*a
      rw [Independent.two.1.mulComm 1 a]
      exact congrArg (fun b => b*a) (Independent.two.1.mulOne a)
    rw [r.homogeneous,ha]

#check Independent.explicit_two
#print axioms Independent.explicit_two
end Independent

namespace Independent

/-- All primes, without any reference in the theorem type to definitions
outside Std. F m k is the coefficient of T^k after m left adjoints. -/
theorem explicit_all (n : Nat) (hn : 2 ≤ n ∧ ∀ d : Nat, d ∣ n → d = 1 ∨ d = n) :
    let res : Nat → Fin n := fun k => ⟨k % n, Nat.mod_lt k (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hn.1)⟩
    ∃ (A : Type) (z : A) (add br : A → A → A) (P : A → A) (smul : Fin n → A → A),
      (∀ x y w, add (add x y) w = add x (add y w)) ∧
      (∀ x y, add x y = add y x) ∧
      (∀ x, add x z = x) ∧
      (∀ x, ∃ y, add x y = z) ∧
      (∀ x, smul (res 0) x = z) ∧
      (∀ a, smul a z = z) ∧
      (∀ x, smul (res 1) x = x) ∧
      (∀ a b x, smul (a*b) x = smul a (smul b x)) ∧
      (∀ a b x, smul (a+b) x = add (smul a x) (smul b x)) ∧
      (∀ a x y, smul a (add x y) = add (smul a x) (smul a y)) ∧
      (∀ x y w, br (add x y) w = add (br x w) (br y w)) ∧
      (∀ x y w, br x (add y w) = add (br x y) (br x w)) ∧
      (∀ a x y, br (smul a x) y = smul a (br x y)) ∧
      (∀ a x y, br x (smul a y) = smul a (br x y)) ∧
      (∀ x, br x x = z) ∧
      (∀ x y w, add (add (br x (br y w)) (br y (br w x))) (br w (br x y)) = z) ∧
      (∀ x y, br (P x) y = Nat.repeat (br x) n y) ∧
      (∀ a x, P (smul a x) = smul (Nat.repeat (fun b => b*a) n (res 1)) (P x)) ∧
      (∀ x y, ∃ (F : Nat → Nat → A) (s : Nat → A),
        F 0 0 = x ∧ (∀ k, F 0 (k+1) = z) ∧
        (∀ m, F (m+1) 0 = br y (F m 0)) ∧
        (∀ m k, F (m+1) (k+1) = add (br x (F m k)) (br y (F m (k+1)))) ∧
        (∀ k, F (n-1) k = if k+1 < n then smul (res (k+1)) (s (k+1)) else z) ∧
        P (add x y) = add (add (P x) (P y))
          ((List.range (n-1)).foldl (fun a k => add a (s (k+1))) z)) ∧
      (∀ x, ∃ k : Nat, 0 < k ∧ Nat.repeat P k x = x) ∧
      (∀ x, P x = x → x = z) ∧
      (∃ x y, br x y ≠ z ∧
        ∀ S : A → Prop, S z → S x → S y →
          (∀ u v, S u → S v → S (add u v)) →
          (∀ a u, S u → S (smul a u)) →
          (∀ u v, S u → S v → S (br u v)) →
          (∀ u, S u → S (P u)) → ∀ u, S u) ∧
      (∃ e : Nat → A,
        let lin := fun (c : Nat → Fin n) (m : Nat) =>
          (List.range m).foldl (fun a i => add a (smul (c i) (e i))) z
        let expansion := fun x (c : Nat → Fin n) => ∃ m, (∀ i, m ≤ i → c i = res 0) ∧ lin c m = x
        (∀ c m, lin c m = z → ∀ i, i < m → c i = res 0) ∧
        (∀ x, ∃ c, expansion x c ∧ ∀ d, expansion x d → d = c)) := by
  obtain ⟨A,L,S,r,per,fix,pair,e,B⟩ := (Independent.all n hn).2.1
  refine ⟨A,L.zero,L.add,L.bracket,L.P,S,r.addAssoc,r.addComm,r.addZero,r.addInv,
    r.scaleZero,r.zeroVector,r.scaleOne,r.scaleMul,r.scalarAdd,r.vectorAdd,r.leftAdd,
    r.rightAdd,r.leftScale,r.rightScale,r.alt,r.jacobi,
    fun x y => congrFun (r.adjoint x) y,r.homogeneous,?_,per,fix,pair,
    e,B.independent,B.coordinates⟩
  intro x y
  obtain ⟨s,hs,hP⟩ := r.sumLaw x y
  refine ⟨L.adjointPolynomial x y,s,rfl,fun _ => rfl,?_,fun _ _ => rfl,hs,hP⟩
  intro m
  change L.add L.zero (L.bracket y (L.adjointPolynomial x y m 0)) = _
  rw [r.addComm,r.addZero]

#check Independent.explicit_all
#print axioms Independent.explicit_all
end Independent

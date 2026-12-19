import IndexedBasis
import Paper

/-!
# Theorem 1.1 in terms of a basis indexed by natural numbers

This entry point uses only the divisor definition of primality.
The field and restricted Lie operations are defined in AllResidues and
AllQuotients. IndexedBasis proves that the nested lists used in the
quotient construction give unique finite expansions.
-/
namespace Jacobson.Paper
open AllQuotients

theorem theorem11 (n : Nat)
    (hn : 2 ≤ n ∧ ∀ d : Nat, d ∣ n → d = 1 ∨ d = n) :
    ∃ p : Prime, p.value = n ∧ FieldLaws p ∧
      ∃ M : Model p, M.ScalarLaws ∧
        (∀ a : M.A, ∃ w : Word, M.val w = a) ∧
        M.o.br M.x M.y ≠ M.o.zero ∧
        (∀ a, ∃ k : Nat, 0 < k ∧ iter M.o.P k a = a) ∧
        (∀ a, M.o.P a = a → a = M.o.zero) ∧
        ¬ M.finiteSpan ∧
        ∃ e : Nat → M.A,
          (∀ (c : Nat → Fp p) (m : Nat), M.linearSum e c m = M.o.zero →
            ∀ i, i < m → c i = Fp.zero p) ∧
          (∀ x, ∃ c : Nat → Fp p, M.coordinates e x c ∧
            ∀ d : Nat → Fp p, M.coordinates e x d → d = c) := by
  obtain ⟨p,hp,field,M,sc,gen,br,per,fix,dim,chain,basis⟩ := exampleForPrime n hn
  obtain ⟨e,he⟩ := basis.toIndexed
  exact ⟨p,hp,field,M,sc,gen,br,per,fix,dim,e,he.independent,he.expands⟩

#print axioms theorem11
end Jacobson.Paper

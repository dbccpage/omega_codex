import Gln.GaussianModel.MaassForms.RichFields.SiteRelations
import Gln.GaussianModel.MaassForms.RichFields.Subfield
import Gln.GaussianModel.MaassForms.Variety.Cut.Subspaces
import Gln.GaussianModel.MaassForms.Variety.Degree.ProductDistribution

noncomputable section
namespace RankTwoForms.Tails
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Equiv

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {N A N' A' M B C C' D D' X X' W K a : Ω.Sub Unit} {R S T : Set Site} {ε : ℝ}

theorem exc_sup_left_eq_add (X X' D : Ω.Sub Unit) : exc (X ⊔ X') D = exc X (D ⊔ X') + exc X' D := by
  simp only [exc, sup_assoc, sup_comm X' D]; ring

theorem excess_perm₂ (g) (X D : Ω.Sub Unit) : exc (perm g X) (perm g D) = exc X D := by simp

theorem excess_sup_self₅ (D X : Ω.Sub Unit) : exc (D ⊔ X) D = exc X D := by simp [exc, sup_comm]

theorem excess_le_excess_sup_add₂ (X X' D : Ω.Sub Unit) : exc X D ≤ exc X (D ⊔ X') + exc X' D := exc_sup_left_eq_add X X' D ▸ excess_mono₃ le_sup_left le_rfl

theorem exc_sup_add_exc_le {E U V Y Y' : Ω.Sub Unit} (u : U ≤ V) (y : Y ≤ E) (y' : Y' ≤ E) : exc Y (U ⊔ Y') + exc E V ≤ exc Y (V ⊔ Y') + exc E U := by
  have e (U) : exc E U = exc E (U ⊔ (Y ⊔ Y')) + exc Y (U ⊔ Y') + exc Y' U := by rw [Cut.excess_sup_of_le₄ (sup_le y y'), exc_sup_left_eq_add]; ring
  linarith [e U, e V, excess_mono₃ (le_refl Y') u, excess_mono₃ (le_refl E) (sup_le_sup_right u (Y ⊔ Y'))]

theorem exc_inf_inf_of_indep (x : Indep X a) (d : Indep D a) : exc (X ⊓ a) (D ⊓ a) = rk a * exc X D := by simpa [mul_comm] using excess_inf_pow₃ x d

theorem excess_tensor_le (x : Indep X a) (d : Indep D a) (l : X' ≤ X ⊓ a) (l' : D ⊓ a ≤ D') : exc X' D' ≤ rk a * exc X D :=
  exc_inf_inf_of_indep x d ▸ excess_mono₃ l l'

structure Triv (k : SubField Ω) (a N A : Ω.Sub Unit) : Prop where
  mem : k a
  le : a ≤ N
  eq : exc a A = rk a

structure Basis (k : SubField Ω) (a N A : Ω.Sub Unit) : Prop extends Triv k a N A where
  rk : rk a = exc N A

theorem Basis.span (h : Basis k a N A) : N ≤ A ⊔ a := excess_eq_zero₂.1 <| by rw [Cut.excess_sup_of_le₄ h.le, h.eq, h.rk, sub_self]

theorem Basis.perm (h : Basis k a N A) (g) : Basis k (perm g a) (perm g N) (perm g A) :=
  ⟨⟨k.perm_mem g h.mem, by simpa using h.le, by simpa using h.eq⟩, by simpa using h.rk⟩

structure Pt (k F : SubField Ω) where
  le : k ≤ F
  splits : ∀ {N A : Ω.Sub Unit}, k N → F A → ∃ a, k a ∧ A ⊓ a = ⊥ ∧ A ⊓ N ⊔ a = N
  sites : Set Site
  countable : sites.Countable
  part : Ω.Sub Unit
  mass : ℝ
  value : Ω.Sub Unit → Ω.Sub Unit → Ω.Sub Unit
  mass_pos : 0 < mass
  part_mem : k part
  on_part : On sites part
  value_mem : ∀ {N A}, k N → F A → F (value N A)
  on_value : ∀ {S N A}, On S N → On S A → On (sites ∪ S) (value N A)
  value_perm : ∀ {N A} {g : Perm Site}, k N → F A → (∀ s ∈ sites, g s = s) → value (perm g N) (perm g A) = perm g (value N A)
  value_mono : ∀ {N A N' A'}, k N → F A → k N' → F A' → On sitesᶜ N → On sitesᶜ A → N ≤ N' → N ⊓ A ≤ A' → value N A ≤ value N' A'
  value_const : ∀ {N A Q}, k N → F A → k Q → On sitesᶜ Q → Indep N Q → Indep A Q → value N A ⊓ Q ≤ value (N ⊓ Q) A

namespace Pt
variable (p : Pt k F)

open Sites in
theorem avoids_part {u} (h : ¬Hits u p.sites) : Avoids u p.part := ⟨_, h, p.on_part⟩

open Sites in
theorem avoids_value {u} (h : ¬Hits u p.sites) : Avoids u N → Avoids u A → Avoids u (p.value N A) := fun ⟨S, s, n⟩ ⟨T, t, a⟩ =>
  ⟨_, by simpa using ⟨h, s, t⟩, p.on_value (S := S ∪ T) (On.inl n) (On.inr a)⟩

end Pt

scoped macro "apart" : tactic => `(tactic| sites using [← Pt.avoids_part, ← Pt.avoids_value])

scoped macro "member" p:term : tactic => `(tactic| repeat' with_reducible first
  | assumption | exact Class.top _ | exact Class.bot _ | exact Pt.part_mem _ | apply Class.inf | apply Class.sup | apply Pt.value_mem
  | (refine SubField.mono (Pt.le $p) ?_; first | assumption | exact Pt.part_mem _))

namespace Pt
variable (p : Pt k F)

include p in
theorem exists_basis (n : k N) (f : F A) (c : R.Countable) (o : On Rᶜ N := by apart) (o' : On Rᶜ A := by apart) : ∃ a, Basis k a N A ∧ On Rᶜ a := by
  obtain ⟨a, m, d, s⟩ := p.splits n f
  have e : exc a A = rk a := by rw [excess_eq_rank_sub_rank_inf₂, inf_comm, d, rk_bot, sub_zero]
  have b : Basis k a N A := ⟨⟨m, s ▸ le_sup_right, e⟩, by rw [← e, exc, exc, show a ⊔ A = N ⊔ A by order]⟩
  obtain ⟨g, x, y⟩ := exists_perm_off_family (X := ![N, A]) c (by simp [o, o']) fun _ : Unit => a
  exact ⟨_, by simpa only [show perm g N = N from x 0, show perm g A = A from x 1] using b.perm g, y ()⟩

include p in
theorem exists_basis_ge (t : Triv k C N A) (n : k N) (f : F A) (c : R.Countable) (o : On Rᶜ N := by apart) (o' : On Rᶜ A := by apart)
    (o'' : On Rᶜ C := by apart) : ∃ a, Basis k (C ⊔ a) N A ∧ k a ∧ rk a = exc N A - rk C ∧ On Rᶜ a := by
  obtain ⟨a, b, o⟩ := p.exists_basis n (Class.sup _ f (p.le t.mem)) c
  have r : rk a = exc N A - rk C := by rw [b.rk, Cut.excess_sup_of_le₄ t.le, t.eq]
  have s : exc (C ⊔ a) A = exc N A := by rw [sup_comm, exc_sup_left_eq_add, b.eq, t.eq, r]; ring
  have e : rk (C ⊔ a) = exc N A := by linarith [rk_sup_le C a, excess_le_rk₂ (C ⊔ a) A]
  exact ⟨a, ⟨⟨Class.sup _ t.mem b.mem, sup_le t.le b.le, s.trans e.symm⟩, e⟩, b.mem, r, o⟩

theorem value_le (n : k N) (f : F A) (m : k M) (b : F B) (l : a ≤ M) (o : On p.sitesᶜ N := by apart) (o' : On p.sitesᶜ A := by apart)
    (o'' : On p.sitesᶜ M := by apart) (i : Indep N M := by apart) (j : Indep A M := by apart) : p.value N A ⊓ a ≤ p.value (N ⊓ M) (A ⊔ B) :=
  (inf_le_inf_left _ l).trans <| (p.value_const n f m o'' i j).trans <|
    p.value_mono (k.inf n m) f (k.inf n m) (Class.sup _ f b) (Class.inf _ o o'') o' le_rfl (by order)

theorem value_one_le (m : k M) (b : F B) (l : a ≤ M) (o : On p.sitesᶜ M := by apart) : p.value ⊤ ⊥ ⊓ a ≤ p.value M B := by
  simpa using p.value_le (N := ⊤) (A := ⊥) k.top (Class.bot _) m b l

structure Gen (ε : ℝ) (X : Sys Ω) : Prop where
  «over» : X.Over k F
  share : ∀ {N A C}, sys N A = X → On p.sitesᶜ N → On p.sitesᶜ A → On p.sitesᶜ C → k C → C ≤ N →
    |exc (p.part ⊓ C) (p.value N A) - p.mass * exc C A| ≤ ε * (p.mass * exc N A)

def Gives (J : Sys Ω → Sys Ω) : Prop := ∀ ⦃N A⦄, k N → F A → On p.sitesᶜ N → On p.sitesᶜ A → J (sys N A) = sys (p.part ⊓ N) (p.value N A)

namespace Gen
variable {p} (h : p.Gen ε (sys N A))
include h

theorem source : k N := (Sys.over_sys.1 h.over).1
theorem kernel : F A := (Sys.over_sys.1 h.over).2.1
theorem pos : 0 < exc N A := (Sys.over_sys.1 h.over).2.2

theorem bounds (c : k C) (l : C ≤ N) (n : On p.sitesᶜ N := by apart) (a : On p.sitesᶜ A := by apart) (o : On p.sitesᶜ C := by apart) :
    exc (p.part ⊓ C) (p.value N A) ≤ p.mass * exc C A + ε * (p.mass * exc N A) ∧
      p.mass * exc C A ≤ exc (p.part ⊓ C) (p.value N A) + ε * (p.mass * exc N A) := by
  have := abs_le.1 (h.share rfl n a o c l)
  constructor <;> linarith

theorem excess_le_of_constant_le (c : k C) (c' : k C') (l : C ≤ N) (l' : C' ≤ N) (n : On p.sitesᶜ N := by apart) (a : On p.sitesᶜ A := by apart)
    (o : On p.sitesᶜ C := by apart) (o' : On p.sitesᶜ C' := by apart) :
    exc (p.part ⊓ C) (p.value N A ⊔ p.part ⊓ C') ≤ p.mass * exc C (A ⊔ C') + 2 * ε * (p.mass * exc N A) := by
  have x := (h.bounds (Class.sup _ c c') (sup_le l l')).1
  rw [Indep.inf_sup (by apart) (by apart), exc_sup_left_eq_add, exc_sup_left_eq_add] at x
  linarith [(h.bounds c' l').2]

theorem inj (y : p.Gen ε (sys N A * sys M B)) (m : k M) (b : F B) (t : Triv k a M B) (l : X ≤ p.part ⊓ N) (l' : X' ≤ p.part ⊓ N) (S : Set Site)
    (sub : p.sites ⊆ S := by apart) (oN : On (S \ p.sites) N := by apart) (oA : On (S \ p.sites) A := by apart) (oX : On S X := by apart)
    (oX' : On S X' := by apart) (oM : On Sᶜ M := by apart) (oB : On Sᶜ B := by apart) (oa : On Sᶜ a := by apart) :
    rk a * exc X (p.value N A ⊔ X') ≤ exc (X ⊓ a) (p.value (N ⊓ M) (A ⊔ B) ⊔ X' ⊓ a) + 2 * ε * (p.mass * (exc N A * exc M B)) := by
  rw [Cut.sys_mul (by apart)] at y
  have lo := (y.bounds (k.inf h.source t.mem) (inf_le_inf_left _ t.le)).2
  rw [Cut.excess_inf_sup_of_indep (N := N) (by apart), Cut.excess_inf_sup_of_indep (N := N) (by apart), t.eq, ← inf_assoc] at lo
  have ⟨hi, e0⟩ := h.bounds h.source le_rfl
  have le := p.value_le h.source h.kernel m b t.le
  have all : exc (p.part ⊓ N ⊓ a) (p.value N A ⊓ a) = _ := exc_inf_inf_of_indep (by apart) (by apart)
  have r : rk a ≤ exc M B := t.eq ▸ excess_mono₃ t.le le_rfl
  rw [← exc_inf_inf_of_indep (by apart) (by apart), Indep.sup_inf (by apart) (by apart)]
  have := exc_sup_add_exc_le le (inf_le_inf_right a l) (inf_le_inf_right a l')
  linarith [mul_le_mul_of_nonneg_left hi (rk_nonneg a), mul_le_mul_of_nonneg_left r (show 0 ≤ ε * (p.mass * exc N A) by linarith)]

omit h in
theorem inj_one (h : p.Gen ε 1) (y : p.Gen ε (sys M B)) (t : Triv k a M B) (l : X ≤ p.part) (l' : X' ≤ p.part)
    (oX : On p.sites X := by apart) (oX' : On p.sites X' := by apart) (oM : On p.sitesᶜ M := by apart) (oB : On p.sitesᶜ B := by apart)
    (oa : On p.sitesᶜ a := by apart) : rk a * exc X (p.value ⊤ ⊥ ⊔ X') ≤ exc (X ⊓ a) (p.value M B ⊔ X' ⊓ a) + 2 * ε * (p.mass * exc M B) := by
  simpa using inj (N := ⊤) (A := ⊥) (X := X) (X' := X') h (by rwa [← Sys.one_def, one_mul]) y.source y.kernel t (by simpa) (by simpa) p.sites

end Gen

section
variable (c : T.Countable) (d : Disjoint p.sites T) (n : On T N) (a : On T A) (x : (sys N A).Over k F)

@[simps] def mul : Pt k F :=
  haveI m := (Sys.over_sys.1 x).1
  haveI f := (Sys.over_sys.1 x).2.1
  { le := p.le, splits := p.splits, sites := p.sites ∪ T, countable := p.countable.union c, part := p.part ⊓ N, mass := p.mass * exc N A
    value M B := p.value (N ⊓ M) (A ⊔ B)
    mass_pos := mul_pos p.mass_pos (Sys.over_sys.1 x).2.2
    part_mem := k.inf p.part_mem m
    on_part := by apart
    value_mem _ _ := by member p
    on_value _ _ := by apart
    value_perm u v h := by
      rw [← p.value_perm (k.inf m u) (Class.sup _ f v) fun s i => h s (.inl i)]
      simp [On.fixed n fun s i => h s (.inr i), On.fixed a fun s i => h s (.inr i)]
    value_mono {M B M' B'} _ _ _ _ _ _ l l' := by
      refine p.value_mono (by member p) (by member p) (by member p) (by member p) (by apart) (by apart) (inf_le_inf_left _ l) ?_
      rw [Degree.kernel_mul n a (by apart) (by apart)]; order
    value_const _ _ q _ _ _ := by
      rw [← inf_assoc]; exact p.value_const (by member p) (by member p) q (by apart) (by apart) (by apart) }

@[simps] def times : Pt k F :=
  have _ := d
  haveI m := (Sys.over_sys.1 x).1
  haveI f := (Sys.over_sys.1 x).2.1
  { le := p.le, splits := p.splits, sites := p.sites ∪ T, countable := p.countable.union c, part := p.part ⊓ N, mass := p.mass * exc N A
    value M B := p.value M B ⊔ A
    mass_pos := mul_pos p.mass_pos (Sys.over_sys.1 x).2.2
    part_mem := k.inf p.part_mem m
    on_part := by apart
    value_mem _ _ := by member p
    on_value _ _ := by apart
    value_perm u v h := by simp [p.value_perm u v fun s i => h s (.inl i), On.fixed a fun s i => h s (.inr i)]
    value_mono u v u' v' _ _ l l' := sup_le_sup_right (p.value_mono u v u' v' (by apart) (by apart) l l') _
    value_const {M B Q} u v q _ i j := by
      rw [Indep.sup_inf (by apart) (by apart)]
      exact sup_le_sup (p.value_const u v q (by apart) i j) inf_le_left }

variable {p} {J : Sys Ω → Sys Ω}

theorem Gives.mul (h : p.Gives J) : (p.mul c d n a x).Gives fun X => J (sys N A * X) := fun M B m b o o' => by
  have ⟨_, _, _⟩ := Sys.over_sys.1 x
  simp only [mul_sites, mul_part, mul_value] at *
  rw [Cut.sys_mul (by apart), h (by member p) (by member p) (by apart) (by apart), inf_assoc]

theorem Gives.times (h : p.Gives J) : (p.times c d n a x).Gives fun X => J X * sys N A := fun M B m b o o' => by
  simp only [times_sites, times_part, times_value] at *
  rw [h m b (by apart) (by apart), Cut.sys_mul (by apart), inf_right_comm]

theorem Gen.mul {X} (h : p.Gen ε (sys N A * X)) (y : X.Over k F) : (p.mul c d n a x).Gen ε X := by
  refine ⟨y, ?_⟩
  rintro M B C rfl _ _ _ m l
  simp only [mul_sites, mul_part, mul_value, mul_mass] at *
  have := h.share (C := N ⊓ C) (Cut.sys_mul (by apart)).symm (by apart) (by apart) (by apart) (k.inf (Sys.over_sys.1 x).1 m) (inf_le_inf_left _ l)
  rwa [Cut.excess_inf_sup_of_indep (N := N) (by apart), Cut.excess_inf_sup_of_indep (N := N) (by apart), ← inf_assoc, ← mul_assoc p.mass, ← mul_assoc p.mass] at this

theorem Gen.times {X} (h : p.Gen ε X) : (p.times c d n a x).Gen ε X := by
  refine ⟨h.over, fun e _ _ _ m l => ?_⟩
  simp only [times_sites, times_part, times_value, times_mass] at *
  have := abs_le.1 (h.share e (by apart) (by apart) (by apart) m l)
  rw [inf_right_comm, Cut.excess_inf_sup_of_indep (by apart), abs_le]
  constructor <;> nlinarith [exc_nonneg N A]

end
end Pt
end RankTwoForms.Tails

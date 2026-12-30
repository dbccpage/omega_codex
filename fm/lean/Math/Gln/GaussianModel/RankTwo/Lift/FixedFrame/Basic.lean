import Gln.GaussianModel.RankTwo.Lift.FixedFrame.Defs
import Gln.GaussianModel.RankTwo.Lift.BoundedHeight.SystemCopies
import Gln.GaussianModel.RankTwo.Lift.Basic.Frame
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.Product

noncomputable section
namespace RankTwoForms
open GaussianFoundations hiding Apart
open GaussianFoundations.Galois Maass ValuedField Set Heights

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {v : Weight P} {θ θ' ξ μ Λ Λ' c : ℝ} {R : K.Sub Unit} {N N' M Q : Space K P} {X Y J : K.Mod Unit}

namespace Lift.Fixed.Auto
variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {𝓛 : Legs S j}
  {F G : Form 𝓛}

theorem on_sites_source_and_lies_lat (h : N.Valid) : On N.sites N.source ∧ Lies N.sites N.lat := ⟨h.source_on, h.lies⟩
grind_pattern on_sites_source_and_lies_lat => N.Valid
omit [ValuedField K] in theorem on_sites_kernel_of_valid {z} (h : N.Valid) : On N.sites (N.kernel z) := h.kernel_on z
grind_pattern on_sites_kernel_of_valid => N.kernel z
omit [ValuedField K] in theorem valid_of_isConst (h : N.IsConst) : N.Valid := h.1
grind_pattern valid_of_isConst => N.IsConst
theorem isRel (h : N.IsRel v R ξ μ) : N.Valid ∧ On N.sites R := ⟨h.1, h.2⟩
grind_pattern isRel => N.IsRel v R ξ μ
theorem emb {L L' : Lin} [Sited L] [Sited L'] {ι : Type} [Finite ι] {u} {X : L.Sub ι} (σ : SitedFieldEmbedding L L') : Sites.Avoids u X → Sites.Avoids u (σ X) :=
  fun ⟨S, s, h⟩ => ⟨S, s, σ.on h⟩
grind_pattern emb => Sites.Avoids u (σ X)
theorem form (h : F.Valid) : On F.sites F.N ∧ On F.sites F.A ∧ Lies F.sites F.L := ⟨h.source_on, h.kernel_on, h.lies⟩
grind_pattern form => F.Valid
theorem values {u z} (h : F.Valid) : On F.sites (F.B u z) := h.values_on u z
grind_pattern values => F.B u z
theorem is {D s} (h : F.Is D s) : F.Valid := h.1
grind_pattern is => F.Is D s
theorem fits {c : Cheap 𝓛} {P s} (h : c.Fits F P s) : Disjoint F.sites P ∧ On (F.sites ∪ P \ c.R) c.N ∧ c.T ∪ c.R ⊆ P ∧ On c.T c.Z ∧ Disjoint c.T c.R :=
  ⟨h.disjoint, h.on_sites, h.subset, h.scalar.on_sites, (h.down 0).disjoint⟩
grind_pattern fits => c.Fits F P s
theorem isDown {Z : K.Sub Unit} {T U d} (h : IsDown Z T U d) : Disjoint T U ∧ On T Z := ⟨h.1, h.2⟩
grind_pattern isDown => IsDown Z T U d

macro_rules | `(tactic| sites) => `(tactic| sites using [usr Lies.misses_smul, usr Lies.misses_mul, usr Lies.misses_one, usr Lies.misses_summands,
  usr Lies.summands, usr emb, usr Lift.Auto.plain, usr Lift.Auto.late, usr Lift.Auto.frame, usr Lift.Auto.isConst, usr Lift.Auto.source,
  usr Lift.Auto.kernel, usr Lift.Auto.rel, usr Lift.Auto.zero, usr on_sites_source_and_lies_lat, usr on_sites_kernel_of_valid, usr valid_of_isConst, usr isRel, usr form, usr values, usr is,
  usr fits, usr isDown, = Amb.mul_sites, = Amb.mul_source, = Amb.mul_kernel, = Amb.const_sites, = Amb.const_source, = Amb.const_kernel, = Space.mul_sites,
  = Space.mul_source, = Space.mul_kernel, = Space.const_sites, = Space.const_source, = Space.const_kernel, = Form.mul_sites, = Form.mul_N, = Form.mul_A,
  = Form.space_sites, = Form.space_source, = Form.space_kernel, = Form.amb_sites, = Form.const_sites, = Form.const_N])

theorem _root_.RankTwoForms.Lift.Form.Valid.space (f : F.Valid) (u) : (F.space u).Valid :=
  ⟨f.countable, by sites, f.values_on u, fun z => by simpa [f.lat, ← lat_emb f.neutral u] using (f.amb u).rank_eq z, f.rank_pos⟩

syntax (name := validTactic) &"valid" : tactic

macro_rules (kind := validTactic) | `(tactic| valid) => `(tactic| focus first
  | hyp
  | (with_reducible apply Space.Valid.mul); valid; valid; sites
  | (with_reducible apply Form.Valid.mul); valid; valid; sites
  | (with_reducible apply Form.Valid.space); valid
  | (with_reducible apply Form.Valid.amb); valid
  | (with_reducible apply valid_of_isConst); hyp
  | (with_reducible apply Form.Is.valid); hyp; done
  | (with_reducible apply Set.Countable.union) <;> valid
  | (with_reducible apply Space.Valid.countable); valid
  | (with_reducible apply Form.Valid.countable); valid
  | fail "valid could not prove this goal")

macro_rules | `(tactic| gcongr_discharger) => `(tactic| first
  | (simp only [rk_nonneg, exc_nonneg, len_nonneg]; done)
  | (with_reducible refine (Space.Valid.rank_pos ?_).le); valid
  | (with_reducible refine (Form.Valid.rank_pos ?_).le); valid)

end Lift.Fixed.Auto

theorem Lift.Fixed.twist_le_self (p : 0 ≤ θ) (X : K.Mod Unit) : twist θ X ≤ X := by simpa using twist_le_twist p (le_refl X)

theorem Lift.Fixed.len_inf_sub (X J : K.Mod Unit) (R : K.Sub Unit) (w : X ≲ J := by within) (a : Apart (sub R) X := by sites)
    (b : Apart (sub R) J := by sites) : len (X ⊓ sub R) J = rk R * len X J := by
  have := len_mul_left X J (lat R)
  rwa [mul_lat, mul_lat, len_inf_of_le inf_le_right, fibreRank_lat, mul_comm] at this

namespace Heights.Space

def bulk (N : Space K P) (v : Weight P) (θ Λ : ℝ) (X : K.Mod Unit) : ℝ := v.lenHull Λ X (N.vanish fun _ => θ) / N.rank

abbrev part (N : Space K P) (v : Weight P) (θ : ℝ) (X : K.Mod Unit) : ℝ := N.share v (fun _ => θ) X

theorem lat_inf_sub (N M : Space K P) : (N * M).lat = N.lat ⊓ sub M.source := by simp [Space.lat, ValuedField.lat, inf_right_comm]

theorem inf_le_lat (l : X ≤ N.lat) (M : Space K P) : X ⊓ sub M.source ≤ (N * M).lat := by rw [lat_inf_sub]; gcongr

theorem lat_mono (N : Space K P) {Q M : Space K P} (l : Q.source ≤ M.source) : (N * Q).lat ≤ (N * M).lat := by rw [lat_inf_sub, lat_inf_sub]; gcongr

theorem IsConst.kernel_bot (q : Q.IsConst) (z) : Q.kernel z = ⊥ := by rw [q.2]; rfl

theorem IsConst.rk_source (q : Q.IsConst) : rk Q.source = Q.rank := (congrArg rank q.2).symm

theorem IsConst.times (q : Q.IsConst) (m : M.IsConst) (d : Disjoint Q.sites M.sites := by sites) : (Q * M).IsConst := by
  refine ⟨by valid, Space.ext rfl rfl (funext fun z => by simp [q.kernel_bot, m.kernel_bot]) ?_⟩
  have i : Indep Q.source M.source := by sites
  simp [i.rk_inf, q.rk_source, m.rk_source]

theorem lenShare_restrict (s : Set P) (l : X ≤ N.lat) : (v.restrict s).lenShare (N.vanish fun _ => θ) X = v.lenShare (N.vanish (s.indicator fun _ => θ)) X := by
  refine (v.restrict_apply ..).trans (congrArg v (funext fun z => ?_))
  by_cases h : z ∈ s
  · simp [h, vanish_apply]
  · simpa [h] using (len_of_le (l.trans (le_vanish (by simp [h])))).symm

theorem part_restrict (s : Set P) (l : X ≤ N.lat) : N.part (v.restrict s) θ X = N.share v (s.indicator fun _ => θ) X :=
  congrArg (· / N.rank) (lenShare_restrict s l)

theorem lenHull_restrict (s : Set P) (l : X ≤ N.lat) :
    (v.restrict s).lenHull Λ X (N.vanish fun _ => θ) = v.lenHull Λ X (N.vanish (s.indicator fun _ => θ)) :=
  iInf_congr fun J => by rw [lenShare_restrict s (J.2.1.trans l)]

theorem part_inf (N M : Space K P) (v θ) (x : X ≤ N.lat) (n : N.Valid := by valid) (m : M.Valid := by valid) (d : Disjoint N.sites M.sites := by sites)
    (o : Lies M.sitesᶜ X := by sites) : (N * M).part v θ (X ⊓ sub M.source) = N.part v θ X := by
  rw [← mul_lat]; exact share_mul_right n m d v _ o

namespace Valid
variable (n : N.Valid)
include n

theorem bulk_le (v θ Λ) (x : X ≤ N.lat) (i : J ≤ N.lat) (w : X ≲ J := by within) (l : 0 ≤ Λ := by positivity) :
    N.bulk v θ Λ X ≤ len X J / N.rank + Λ * N.part v θ J := by
  have := n.rank_pos
  rw [bulk, part, share, ← mul_div_assoc, ← add_div]
  grw [v.lenHull_le_inf Λ X (N.vanish fun _ => θ) J, v.lenShare_le_lenShare (N.vanish fun _ => θ) (inf_le_right (a := X) (b := J))]

theorem bulk_le_part (v θ Λ) (x : X ≤ N.lat) (l : 0 ≤ Λ := by positivity) : N.bulk v θ Λ X ≤ Λ * N.part v θ X := by
  simpa using n.bulk_le v θ Λ x x

theorem le_bulk (h : ∀ J ≤ X, X ≲ J → c ≤ len X J / N.rank + Λ * N.part v θ J) : c ≤ N.bulk v θ Λ X := by
  refine (le_div_iff₀ n.rank_pos).2 (v.le_lenHull fun J i w => (le_div_iff₀ n.rank_pos).1 ?_)
  rw [add_div, mul_div_assoc]
  exact h J i w

theorem bulk_inf (q : Q.IsConst) (v θ Λ) (x : X ≤ N.lat) (d : Disjoint N.sites Q.sites := by sites) (o : Lies Q.sitesᶜ X := by sites)
    (l : 0 ≤ Λ := by positivity) : (N * Q).bulk v θ Λ (X ⊓ sub Q.source) = N.bulk v θ Λ X := by
  have := n.hasLim
  have e := v.lenHull_smul_vanish (S := Q.sitesᶜ) (A := N.kernel) (fun z => by sites) Λ Q.lat X N.lat fun _ => θ
  have k : (N * Q).kernel = N.kernel := funext fun z => by simp [q.kernel_bot]
  rw [bulk, Space.vanish, k, lat_mul n q.1 d, ← mul_lat, mul_comm X, mul_comm N.lat]
  refine (congrArg (· / _) e).trans ?_
  rw [span_lat, q.rk_source, mul_rank, mul_comm, mul_div_mul_right _ _ q.1.rank_pos.ne', bulk]

end Valid

end Heights.Space
end RankTwoForms

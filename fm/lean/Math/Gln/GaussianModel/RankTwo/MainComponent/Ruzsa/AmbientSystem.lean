import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.Product
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.SampledSystems
import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.Basis

noncomputable section
namespace RankTwoForms.Component.Ruzsa
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type}

variable (K P) in
@[ext] structure AmbientSystem where
  sites : Set Site
  lat : K.Mod Unit
  kernel : P → K.Sub Unit
  rank : ℝ

namespace AmbientSystem

@[simps] instance instMul : Mul (AmbientSystem K P) := ⟨fun X Z => ⟨X.sites ∪ Z.sites, X.lat * Z.lat, fun z => X.kernel z ⊔ Z.kernel z, X.rank * Z.rank⟩⟩

instance : CommSemigroup (AmbientSystem K P) where
  mul_assoc _ _ _ := by ext : 1 <;> simp [Set.union_assoc, sup_assoc, mul_assoc, funext_iff]
  mul_comm _ _ := by ext : 1 <;> simp [Set.union_comm, sup_comm, mul_comm, funext_iff]

variable (X : AmbientSystem K P) (w : Weight P) (f : P → ℝ)

structure Valid : Prop where
  countable : X.sites.Countable
  lies : Lies X.sites X.lat
  on (z) : On X.sites (X.kernel z)
  bounded : X.lat ≲ ball 0
  rank_eq (z) : exc (span X.lat) (X.kernel z) = X.rank
  pos : 0 < X.rank

def share (Y : K.Mod Unit) : ℝ := w.lenShare (vanish X.lat X.kernel f) Y / X.rank

def hull (Λ : ℝ) (Y : K.Mod Unit) : ℝ := w.lenHull Λ Y (vanish X.lat X.kernel f) / X.rank

def Low (δ μ ε : ℝ) : Prop := (1 - ε) * μ * δ ≤ X.hull w (fun _ => δ) μ X.lat

def High (δ μ ε : ℝ) : Prop := X.hull w (fun _ => δ) (2 * μ) X.lat ≤ (1 + ε) * μ * δ

variable {X f} {Z : AmbientSystem K P} {Y J : K.Mod Unit} {Λ Λ' δ μ ε : ℝ}

namespace Valid
variable (x : X.Valid)
include x

theorem hasLim : HasLim X.kernel := .of_on x.countable x.on

theorem share_nonneg (l : Y ≲ X.lat) (b : Bdd f := by fun_prop) : 0 ≤ X.share w f Y := div_nonneg (w.lenShare_nonneg _ _) x.pos.le

theorem share_mono (i : J ≤ Y) (l : Y ≲ X.lat) (b : Bdd f := by fun_prop) : X.share w f J ≤ X.share w f Y :=
  div_le_div_of_nonneg_right (w.lenShare_le_lenShare _ i) x.pos.le

theorem share_sup_le (l : Y ≲ X.lat) (j : J ≲ X.lat) (b : Bdd f := by fun_prop) : X.share w f (Y ⊔ J) ≤ X.share w f Y + X.share w f J :=
  (div_le_div_of_nonneg_right (w.lenShare_sup_le _ Y J) x.pos.le).trans_eq (add_div ..)

theorem mean_rank [w.IsMean] : w.share X.kernel (span X.lat) = X.rank := by simp [Weight.share, x.rank_eq]

theorem share_lat [w.IsMean] (p : 0 ≤ δ) : X.share w (fun _ => δ) X.lat = δ := by
  rw [share, w.lenShare_vanish_const _ _ p x.bounded, x.mean_rank w, mul_div_cancel_right₀ _ x.pos.ne']

theorem hull_le (j : J ≲ X.lat) (v : Y ≲ J) (p : 0 ≤ Λ) (b : Bdd f := by fun_prop) : X.hull w f Λ Y ≤ len Y J / X.rank + Λ * X.share w f J := by
  have := x.pos
  grw [← x.share_mono w (inf_le_right (a := Y)) j, hull, w.lenHull_le_inf Λ Y _ J, share, add_div, mul_div_assoc]

theorem hull_mono (i : J ≤ Y) (l : Y ≲ X.lat) (p : 0 ≤ Λ) (q : Λ ≤ Λ') (b : Bdd f := by fun_prop) : X.hull w f Λ J ≤ X.hull w f Λ' Y :=
  div_le_div_of_nonneg_right (w.lenHull_mono q i fun _ => le_rfl) x.pos.le

theorem exists_min (f : P → ℝ) (l : Y ≲ X.lat) (p : 0 ≤ Λ) (b : Bdd f := by fun_prop) :
    ∃ J ≤ Y, Y ≲ J ∧ len Y J / X.rank + Λ * X.share w f J = X.hull w f Λ Y ∧ ∀ {T}, X.sites ⊆ T → Lies T Y → Lies T J := by
  have m := w.isLenMinimiser Λ Y (vanish X.lat X.kernel f)
  refine ⟨_, m.le, m.within, by rw [hull, ← m.eq, share]; ring, fun s y => ?_⟩
  obtain ⟨U, u, c, y⟩ := Lies.exists_countable y
  exact Lies.mono (w.lies_lenMinimiser Λ (x.countable.union c) (Lies.inr y) fun z => Lies.inl (Lies.vanish x.lies (x.on z))) (Set.union_subset s u)

theorem low_iff [w.IsMean] (p : 0 ≤ δ) : X.Low w δ μ ε ↔ w.lengthDeficit μ X.lat (vanish X.lat X.kernel fun _ => δ) ≤ ε * μ * δ * X.rank := by
  rw [Low, hull, le_div_iff₀ x.pos, Weight.lengthDeficit, w.lenShare_vanish_const _ _ p x.bounded, x.mean_rank w]
  constructor <;> intro <;> linarith

theorem hull_le_share [w.IsMean] (lo : X.Low w δ μ ε) (hi : X.High w δ μ ε) (l : Y ≤ X.lat) (p : 0 ≤ δ) (m : 0 ≤ μ) :
    X.hull w (fun _ => δ) (2 * μ) Y ≤ μ * (X.share w (fun _ => δ) Y + 2 * ε * δ) := by
  set B := vanish X.lat X.kernel fun _ => δ
  have u : X.lat ≲ᵤ B := by unfold B; within_all
  have a := w.lenHull_add_quot (2 * μ) l B
  have b : w.lenHull μ X.lat (B · ⊔ Y) ≤ w.lenHull (2 * μ) X.lat (B · ⊔ Y) := w.lenHull_mono (by linarith) le_rfl fun _ => le_rfl
  have c : w.lengthDeficit μ X.lat (B · ⊔ Y) ≤ w.lengthDeficit μ X.lat B := w.lengthDeficit_mono le_rfl fun _ => le_sup_left
  rw [Weight.lengthDeficit, Weight.lengthDeficit, w.lenShare_quot l B] at c
  have := x.pos
  rw [Low, hull] at lo; rw [High, hull] at hi; rw [hull, share]
  linear_combination (a + b + c) / X.rank + lo + hi

variable (z : Z.Valid) (d : Disjoint X.sites Z.sites)
include z d

protected theorem mul : (X * Z).Valid := by
  have ⟨c, l, o, b, r, p⟩ := x; have ⟨c', l', o', b', r', p'⟩ := z
  refine ⟨c.union c', by simp only [mul_sites, mul_lat]; sites, fun z => by simp only [mul_sites, mul_kernel]; sites [o z, o' z],
    (smul_within (Y := Z.lat) b).trans b', fun u => ?_, mul_pos p p'⟩
  rw [mul_lat, span_mul, mul_kernel, excess_inf_sup_of_on_compl₂ (Lies.span l) (o u) (On.compl (Lies.span l') d) (On.compl (o' u) d), r, r', mul_rank]

theorem mul_le (l : Y ≤ X.lat) (y : Lies Z.sitesᶜ Y) : Y * Z.lat ≤ (X * Z).lat := by
  have := x.lies; have := z.lies; rw [mul_lat]; gcongr

theorem share_mul (l : Y ≲ X.lat) (y : Lies Z.sitesᶜ Y) : (X * Z).share w f (Y * Z.lat) = X.share w f Y := by
  have := x.lies; have := z.lies
  have := w.lenShare_smul_vanish (S := Z.sitesᶜ) (fun u => On.compl (x.on u) d.symm) (by simpa using z.on) Z.lat X.lat Y f z.bounded
  simp only [pow_unit, z.rank_eq, Weight.const_mul, ← mul_eq_smul, mul_comm Z.lat] at this
  exact (congrArg (· / _) this).trans (by rw [mul_rank, mul_comm X.rank, mul_div_mul_left _ _ z.pos.ne']; rfl)

theorem hull_le_mul (l : Y ≤ X.lat) (y : Lies Z.sitesᶜ Y) (p : 0 ≤ Λ) (b : Bdd f := by fun_prop) : X.hull w f Λ Y ≤ (X * Z).hull w f Λ (Y * Z.lat) := by
  have := x.lies; have := z.lies; have := x.hasLim; have := x.pos; have := z.pos
  have := w.mul_lenHull_le_smul (S := Z.sitesᶜ) (fun u => On.compl (x.on u) d.symm) (by simpa using z.on) Z.rank Λ l (.refl Z.lat) f (fun _ => 0)
    z.bounded x.bounded
  simp only [pow_unit, z.rank_eq, ← mul_eq_smul, mul_comm Z.lat, twist_zero, fun J => len_of_le (le_sup_left (a := Z.lat) (b := J)), sub_self, posPart_zero, zero_mul, Weight.const,
    mul_zero, add_zero] at this
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right this (x.mul z d).pos.le)
  rw [hull, mul_rank]; field_simp

theorem le_hull_mul [w.IsMean] (lo : Z.Low w δ μ ε) (l : Y ≤ X.lat) (y : Lies Z.sitesᶜ Y) (p : 0 < δ) (m : 0 ≤ μ) :
    μ * (X.share w (fun _ => δ) Y - ε * δ) ≤ (X * Z).hull w (fun _ => δ) μ (Y * Z.lat) := by
  have := x.lies; have := z.lies; have := z.hasLim; have := x.pos; have := z.pos; have := x.bounded
  have i := x.mul_le z d l y
  have a := w.deficitAt_smul_le z.on (fun u => On.compl (x.on u) d.symm) X.rank δ μ Y Z.lat (by within) z.bounded
  have e (u) : (exc (span Y) (X.kernel u) - X.rank)⁺ = 0 := by rw [posPart_eq_zero, sub_nonpos, ← x.rank_eq u]; gcongr
  simp only [e, pow_unit, zero_mul, Weight.const, mul_zero, add_zero, Weight.deficitAt, ← mul_div_assoc, div_le_div_iff_of_pos_right p] at a
  have b : w.lengthDeficit μ (Y * Z.lat) (vanish (X * Z).lat (X * Z).kernel fun _ => δ) ≤
      w.lengthDeficit μ (Y * Z.lat) (vanish (Y * Z.lat) (fun u => Z.kernel u ⊔ X.kernel u) fun _ => δ) :=
    w.lengthDeficit_mono le_rfl fun _ => vanish_mono i (fun _ => (sup_comm ..).le) fun _ => le_rfl
  replace b := b.trans a
  grw [(z.low_iff w p.le).1 lo, Weight.lengthDeficit] at b
  rw [← x.share_mul w z d l.within y, share, hull, mul_rank]; field_simp; linarith

end Valid

def IsPlainLatticeOf (X : AmbientSystem K P) (Y : Samp K P) : Prop :=
  ∃ (E : K.Sub Unit) (b : Basis X.lat E), On X.sites b.rel ∧ (sampledSystem₂ E fun z => b.rel.relPreimage (X.kernel z)) = Y

variable {Y Y' : Samp K P} {T : Set Site}

theorem Valid.is_plain (x : X.Valid) {E} (e : X.lat = ValuedField.lat E) : X.IsPlainLatticeOf (sampledSystem₂ E X.kernel) := by
  have := x.hasLim; have o := x.lies; rw [e, lies_lat] at o
  refine ⟨E, ⟨E.comap .fst ⊓ relOfMat 1, (graphIso_refl E).1, (graphIso_refl E).2, ?_⟩, Class.inf _ (Class.comap _ o) (Class.relOfMat ..), sampled_congr fun z => ?_⟩
  · rw [e, ValuedField.lat]; ext; rw [mem_relImage]; simp [and_comm]
  · ext; simp +contextual

theorem Valid.mono (x : X.Valid) (c : T.Countable) (l : X.sites ⊆ T) : ({ X with sites := T } : AmbientSystem K P).Valid :=
  ⟨c, Lies.mono x.lies l, fun z => On.mono (x.on z) l, x.bounded, x.rank_eq, x.pos⟩

theorem Valid.exists_is (x : X.Valid) (c : T.Countable) (d : Disjoint X.sites T) :
    ∃ U Y, U.Countable ∧ X.sites ⊆ U ∧ Disjoint U T ∧ ({ X with sites := U } : AmbientSystem K P).IsPlainLatticeOf Y := by
  have := x.lies
  obtain ⟨b, o⟩ := exists_basis_off (M := X.lat) (E := span X.lat) (fibreRank_eq₂ _ x.bounded).symm c (by sites) (by sites)
  obtain ⟨U, u, s, o⟩ := On.exists_countable o
  exact ⟨X.sites ∪ U, _, x.countable.union s, by simp, by sites, _, b, On.inr o, rfl⟩

theorem exists_plain {r : ℝ} (p : 0 < r) (h : ∀ z, Y.rank z = r) (c : T.Countable) :
    ∃ X : AmbientSystem K P, X.Valid ∧ Disjoint T X.sites ∧ X.IsPlainLatticeOf Y := by
  obtain ⟨N, A, U, u, d, n, a, -, rfl⟩ := Y.exists_off c
  have := HasLim.of_on u a
  have x : Valid ⟨U, ValuedField.lat N, A, r⟩ := ⟨u, lies_lat.2 n, a, by simp, by simpa using h, p⟩
  exact ⟨_, x, d, x.is_plain rfl⟩

namespace IsPlainLatticeOf
variable (h : X.IsPlainLatticeOf Y) (x : X.Valid)
include h x

protected theorem mul (k : Z.IsPlainLatticeOf Y') (z : Z.Valid) (d : Disjoint X.sites Z.sites) : (X * Z).IsPlainLatticeOf (Y * Y') := by
  obtain ⟨E, b, o, rfl⟩ := h; obtain ⟨F, c, o', rfl⟩ := k
  have := x.hasLim; have := z.hasLim; have := (x.mul z d).hasLim
  have e : On X.sites E := b.source ▸ Class.map _ o
  have f : On X.sitesᶜ F := On.compl (c.source ▸ Class.map _ o') d
  have a (u) : On X.sites (b.rel.relPreimage (X.kernel u)) := by sites [x.on u]
  have a' (u) : On X.sitesᶜ (c.rel.relPreimage (Z.kernel u)) := by sites [z.on u]
  refine ⟨_, b.mul c, Basis.on_mul (On.inl o) (On.inr o'), ?_⟩
  rw [sampledSystem_mul e a f a']
  refine sampled_congr fun u => ?_
  rw [← inf_inf_sup e (a u) f (a' u)]
  refine (congrArg (E ⊓ F ⊓ ·) (b.relPreimage_mul c (A := X.kernel u) (A' := Z.kernel u) (by sites [x.on u, z.on u]))).trans ?_
  have l := b.relPreimage_le (X.kernel u); have l' := c.relPreimage_le (Z.kernel u)
  rw [inf_of_le_right l, inf_of_le_right l', inf_of_le_right (by order), inf_comm E F, inf_assoc, inf_comm E (_ ⊔ _), sup_inf_assoc_of_le _ l,
    inf_comm _ E, ← inf_sup_assoc_of_le _ (by order), inf_comm F]

theorem iso : Y.Iso (sampledSystem₂ (span X.lat) X.kernel) := by
  obtain ⟨E, b, -, rfl⟩ := h
  have := x.hasLim; have i := b.iso
  rw [core_eq_bot x.bounded] at i
  convert Samp.iso_sampled_relImage i (fun z => b.rel.relPreimage (X.kernel z)) using 1
  exact sampled_congr fun z => by simp [i.relImage_relPreimage, inf_comm]

theorem rank_eq (z) : Y.rank z = X.rank := by have := x.hasLim; simp [(h.iso x).rank_eq, x.rank_eq]

theorem mean_rank [w.IsMean] : w Y.rank = X.rank := by simp [funext (h.rank_eq x)]

theorem hull_eq (p : 0 < δ) : X.hull w (fun _ => δ) Λ X.lat = Y.hullAt w δ Λ / X.rank * δ := by
  obtain ⟨E, b, -, rfl⟩ := h
  have := x.hasLim
  rw [Samp.hullAt_sampled, w.hullAt_down, hull, ← w.mul_hullAt ..]; ring

theorem low_iff [w.IsMean] (p : 0 < δ) : X.Low w δ μ ε ↔ (1 - ε) * μ * w Y.rank ≤ Y.hullAt w δ μ := by
  rw [Low, h.hull_eq w x p, mul_le_mul_iff_left₀ p, le_div_iff₀ x.pos, h.mean_rank w x]

theorem high [w.IsMean] (p : 0 < δ) (m : 0 ≤ μ) (l : Y.hull w (2 * μ) ≤ (1 + ε) * μ * w Y.rank) : X.High w δ μ ε := by
  rw [High, h.hull_eq w x p, mul_le_mul_iff_left₀ p, div_le_iff₀ x.pos, ← h.mean_rank w x]; exact (Y.hullAt_le_hull w δ _).trans l

end IsPlainLatticeOf
end AmbientSystem
end RankTwoForms.Component.Ruzsa

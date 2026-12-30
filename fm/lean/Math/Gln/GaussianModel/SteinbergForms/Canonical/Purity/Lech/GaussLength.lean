import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Lech.GaussValues
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Lengths.FrameAbsorption

noncomputable section
namespace SteinbergForms.Canonical.Folding
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filling Filter Topology PairedFactors
open Cover.Lengths (Reads value)
open SteinbergRankThree (Bop)
open Maass.Reduction.ValuationRanks.Valuations (diag diag_apply)
variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {X : Target Y} {σ : Scales} {ι : Type} [Finite ι] {S U : Set Site}
  {B : Y.Pt → K.Sub Unit} {u v w z : Width} {b c e θ ε : ℝ} {ψ : Cell X.G} {l : Filter ℝ} {f : Y.Pt → Bop K}
set_option linter.unusedSectionVars false

variable (X) in
def Suits (w : Width) (ψ : Cell X.G) : Prop := w.Pos ∧ ψ.supp ⊆ X.V.nhd ∧ X.V.bound • ψ.peak ≤ w

theorem Suits.mono (h : Suits X v ψ) (l : v ≤ w) : Suits X w ψ := ⟨h.1.mono l, h.2.1, h.2.2.trans l⟩

variable (X) in
theorem thin_suits (p : w.Pos) : ∀ᶠ ψ in X.G.thin, Suits X w ψ := by
  filter_upwards [Cell.thin_support X.nhd_mem, thin_peak X (a := 0) p] with ψ s l using ⟨p, s, fun i => by simpa using l i⟩

variable (X σ) in
structure Kernels where
  Z (w : Width) : Cell X.G → Y.Pt → K.Sub (Fin (Y.dim (σ.div w)))
  le (w ψ y) : Z w ψ y ≤ Y.frame _
  on (w ψ y) : On Y.sites (Z w ψ y)
  exc_eq {w : Width} {ψ : Cell X.G} : Suits X w ψ → ∀ y, exc (Y.frame _) (Z w ψ y) = σ.unit Y * ψ.area
  stable {v w : Width} {ψ : Cell X.G} {f : Y.Pt → Bop K} : Suits X v ψ → Width.Pos w → Y.Acts (σ.div v) (σ.div w) f → ∀ y, (Y.act _ _ f).image (Z v ψ y) ≤ Z w ψ y
  exists_pack {w : Width} {U : Set Site} : Width.Pos w → U.Countable → ∃ p : X.Pack w (σ.div w), Disjoint U p.sites ∧ ∀ ψ y, p.φ.image (p.R.K (X.pt y) ψ) ≤ Z w ψ y

theorem act_packed {D} (p : X.Pack v D) {M} (i : M ≤ lat (Y.frame D)) : p.φ.act (ball 0 ⊓ p.φ.submodulePreimage (M ⊓ (sub p.Q).pow _)) = M ⊓ (sub p.Q).pow _ := by
  rw [act_inf_preact, inf_eq_right, p.onto, ← Lax.map_pow]; grw [i]; simp only [lat, Hom.map_inf]; order

namespace Kernels
variable (𝒦 : Kernels X σ)

include 𝒦 in
theorem packs : X.Packs σ.div := fun _ p _ u => (𝒦.exists_pack p u).imp fun _ => And.left

variable {p : X.Pack v (σ.div v)} (h : ∀ ψ y, p.φ.image (p.R.K (X.pt y) ψ) ≤ 𝒦.Z v ψ y) (s : Suits X v ψ)
include h s

theorem Z_eq (y) : p.Z ψ y = p.φ.preimage (𝒦.Z v ψ y) := by
  refine eq_of_le_of_rk_le (sup_le (Lin.Map.image_le_iff.1 (h ψ y)) (Lin.Map.preimage_mono _ bot_le)) ?_
  have a : exc ⊤ (p.Z ψ y) = p.R.unit * ψ.area := (Scales.reader p v).excess_top_Z_eq_unit_mul_area ⟨p.mem, s.2.1, s.2.2.trans p.width_eq.ge⟩ y
  have b := FilledFibreForms.excess_preimage₄ p.φ ⊤ (𝒦.Z v ψ y)
  have := p.on_Q; have := p.disjoint; have := Y.on_frame (σ.div v); have := 𝒦.on v ψ y
  rw [show p.φ.image ⊤ = Y.frame _ ⊓ p.Q.pow _ by simpa using congrArg (span ·) p.onto, GaussianFoundations.excess_eq_rank_sub_rank_inf₂ (_ ⊓ _), inf_right_comm, rk_inf_pow (by sites), rk_inf_pow (by sites),
    ← sub_mul, ← GaussianFoundations.excess_eq_rank_sub_rank_inf₂, 𝒦.exc_eq s] at b
  rw [excess_of_ge₂ le_top] at a b; rw [Scales.unit_eq p] at a; linarith

theorem dep_packed (z : 0 < θ) {M} (i : M ≤ lat (Y.frame _)) (o : Lies p.sitesᶜ M) (y) :
    dep θ (p.φ.submodulePreimage (M ⊓ (sub p.Q).pow _)) (sub (p.Z ψ y)) = rk p.Q * dep θ M (sub (𝒦.Z v ψ y)) := by
  have := p.disjoint; have := Y.on_frame (σ.div v); have := 𝒦.on v ψ y
  have e {M} (i : M ≤ lat (Y.frame _)) (o : Lies p.sitesᶜ M) :
      dep θ (p.φ.submodulePreimage (M ⊓ (sub p.Q).pow _)) (p.φ.submodulePreimage (ball θ ⊔ sub (𝒦.Z v ψ y))) = rk p.Q * dep θ M (sub (𝒦.Z v ψ y)) := by
    rw [← dep_inf_ball, inf_comm, ← dep_act (p.onto.trans_le (lat_le_ball _)) inf_le_left, act_packed p i, dep_inf_pow p.on_Q]
  have le : sub (p.Z ψ y) ≤ p.φ.submodulePreimage (ball θ ⊔ sub (𝒦.Z v ψ y)) := by
    rw [← act_le_iff, act_sub]; exact le_sup_of_le_right (sub.mono (Lin.Map.image_le_iff.2 (𝒦.Z_eq h s y).le))
  rw [← e i o]
  refine le_antisymm ?_ (dep_mono le_rfl le)
  have a : exc ⊤ (p.Z ψ y) = p.R.unit * ψ.area := (Scales.reader p v).excess_top_Z_eq_unit_mul_area ⟨p.mem, s.2.1, s.2.2.trans p.width_eq.ge⟩ y
  have b := (e le_rfl (by sites)).ge.trans ((dep_mono le_top le_rfl).trans_eq dep_top)
  have c := dep_triangle z.le (ball 0) (sub (Y.frame _)) (sub (𝒦.Z v ψ y))
  have d := 𝒦.exc_eq s y
  rw [dep_ball z.le, dep_ball z.le, excess_of_ge₂ le_top, excess_of_ge₂ le_top] at c; rw [excess_of_ge₂ (𝒦.le ..)] at d; rw [lat, dep_inf_ball] at b; rw [Scales.unit_eq p] at a
  have := rk_nonneg p.Q
  linear_combination dep_core z.le le le_rfl (p.φ.submodulePreimage (M ⊓ (sub p.Q).pow _)) + θ * a + b + rk p.Q * (c - θ * d)

end Kernels

theorem left_unit (A : K.Sub Unit) : (sub A).left ι = (sub (A.pow ι)).right Unit := by ext; simp [Unique.forall_iff]

theorem Kernels.le_fibres (𝒦 : Kernels X σ) (ℓ : Line X U B w b e) (lt : ∀ i, e < v i) (v₀ : v.Pos) (z₀ : z.Pos) (b₀ : 0 < b) (θ₀ : 0 < θ)
    (vol : X.G.vol (w + (v + v + 1)) ≤ (1 + e) * X.G.vol z) (full : rk (Y.frame (σ.div z)) * ((1 - e) * (b * θ)) ≤ probe Y (σ.div z) θ B (ball 0) (lat (Y.frame (σ.div v))))
    (s : S.Countable) (dS : Disjoint Y.sites S) (d : Disjoint (Y.sites ∪ S) U) {M} (i : M ≤ lat (Y.frame (σ.div v))) (o : Lies (Y.sites ∪ S) M) : ∀ᶠ ψ in X.G.thin,
      ψ.area * (dep θ ((Y.gauss.jet _ (σ.div z)).act M) (sub ((value Y B).pow _)) - rk (Y.frame (σ.div z)) * (2 * e * b * θ)) ≤
        X.G.vol z * b * Y.gauss.mean fun y => dep θ M (sub (𝒦.Z v ψ y)) := by
  obtain ⟨p, off, k⟩ := 𝒦.exists_pack v₀ (s.union ℓ.countable)
  have := p.sites_eq.le; have := p.sites_eq.ge; have := p.on_Q; have := p.disjoint
  have apart : Disjoint p.R.sites (S ∪ U) := by sites
  have fill := fills p ℓ (by sites) z₀ full
  obtain ⟨g, h, -⟩ := exists_pair (r := Scales.reader p z) (r' := Scales.reader p z) (s.union ℓ.countable) s apart apart
  have wd : (Scales.reader p z).R.width = v := p.width_eq
  filter_upwards [(Scales.reader p z).thin, thin_suits X v₀, h.product (u := w + (v + v + 1)) ℓ Set.subset_union_right (wd.symm ▸ lt) (fun i => by simp [wd]; linarith)
    (s.union ℓ.countable) θ₀] with ψ t suits x
  have fibre := 𝒦.dep_packed k suits θ₀ i (by sites)
  have oI : Lies (p.R.sites ∪ S) (ball 0 ⊓ p.φ.submodulePreimage (M ⊓ (sub p.Q).pow _)) := Class.inf _ (by simp) (Lies.lies_submodulePreimage (by sites) (On.inl p.on_φ))
  have jets : (Scales.reader p z).length θ B (ball 0 ⊓ p.φ.submodulePreimage (M ⊓ (sub p.Q).pow _)) = rk p.Q * dep θ ((Y.gauss.jet _ (σ.div z)).act M) (sub ((value Y B).pow _)) := by
    have e (f : K.Map Unit (Fin (Y.dim (σ.div z)))) (N) : (wide Unit f).act N = (f.act N).right Unit := by
      rw [wide, act_comp, ← act_right, act_ofMat]; congr 1
      ext x; simp only [Lin.Sub.mem_map, mem_right]
      exact ⟨by rintro ⟨y, m, rfl⟩ _; simpa using m, fun m => ⟨_, m (), by ext; simp⟩⟩
    have := ℓ.fam.reads.on ℓ.countable ℓ.fam.on; have j := Y.gauss.on_jet (σ.div v) (σ.div z); have := Lies.act o (On.inl j)
    rw [Reader.length, e, left_unit, dep_right, Reader.ρ, act_comp, act_packed p i, ← dep_inf_pow p.on_Q, ← lat_smul, ← lat_smul,
      SteinbergRankThree.act_smul (lies_lat.2 p.on_Q) (by sites) (by sites)]; simp
  simp only [← dep_inf_ball (M := p.φ.submodulePreimage _), inf_comm _ (ball 0 : K.Mod Unit)] at fibre
  have le : ball 0 ⊓ p.φ.submodulePreimage (M ⊓ (sub p.Q).pow _) ≤ ball 0 := inf_le_left
  generalize ball 0 ⊓ p.φ.submodulePreimage (M ⊓ (sub p.Q).pow _) = I at *
  have unit : (Scales.reader p z).R.unit = rk p.Q * σ.unit Y := Scales.unit_eq p
  replace fibre : ∀ y, dep θ I (sub ((Scales.reader p z).Z ψ y)) = _ := fibre
  replace oI : Lies ((Scales.reader p z).R.sites ∪ S) I := oI
  have q₀ : 0 < rk p.Q := pos_of_mul_pos_left (unit ▸ p.R.unit_pos) (σ.unit_pos Y).le
  clear * - x fibre oI jets le unit q₀ fill h t θ₀ b₀ z₀ vol d dS ℓ
  generalize Scales.reader p z = r at *
  replace x := x _ le_rfl I le (by simp) (by sites)
  have := h.fresh; have := h.off; have := r.subset; have := r.on_Z; have pos := r.R.unit_pos; have := ψ.area_nonneg; have := X.G.vol_pos z₀
  have := Lies.copy (Lies.mono oI (Set.union_comm ..).le) fun s m => h.fix s (.inl m)
  have y := r.length_le θ₀ (.const (M := move g I) (by sites)) (ℓ.fam.inl.sup (h.fam t.1).pow.inr) (move_le_ball.2 le) r.jet_le_left
  have q y : dep θ (move g I) (sub (B y ⊔ (perm g (r.Z ψ y)).pow Unit)) ≤ b * dep θ I (sub (r.Z ψ y)) := by
    have := dep_nonneg θ I (sub (r.Z ψ y))
    grw [pow_unit, sup_comm, ← pow_unit (B y), dep_pad θ₀.le (ℓ.fam.on y), ← move_sub, dep_move, ℓ.corank]
  grw [fill.size, Y.gauss.mean.mono q] at y
  simp only [fibre, Weight.const_mul] at y
  simp only [dep_ball θ₀.le, r.excess_top_Z_eq_unit_mul_area t.2, PairedFactors.mean_const, Cell.area_star, ball_smul, twist_zero, fill.size, jets] at x
  rw [σ.rk_frame X z₀]
  refine le_of_mul_le_mul_left ?_ (mul_pos pos q₀)
  linear_combination x + y + r.R.unit * ψ.area * (fill.le + θ * b * r.R.unit * vol + 2 * e * b * θ * X.G.vol z * unit)

theorem le_dep_act (ℓ : Line X U B w b e) (h : Y.gauss.Integral (σ.div v) f) (o : Off (Y.sites ∪ U) f) (p : 0 < θ) {E M} (i : M ≤ lat (Y.gauss.jets E)) :
    dep θ M (sub ((value Y B).pow _)) ≤ dep θ ((Y.gauss.onJets E f).act M) (sub ((value Y B).pow _)) + rk (Y.frame E) * (b * (θ - Y.gauss.length 0 θ f)) := by
  have e (a : Matrix Unit Unit (Bop K)) : Bop.toMap a = Bop.val (a () ()) := by ext; simp [Bop.toMap_apply]
  have x := len_jets (f := .of fun _ _ : Unit => f) ℓ.fam.reads (fun _ _ => ⟨⟨_, h.mem⟩, o.left⟩)
    (by simpa only [HodgeMetricFramesVote.toMap_eq] using (Valued.toMap (Y := Y) (.of fun _ _ : Unit => f) fun _ _ => ⟨_, Y.integral_iff.1 h, height_std .., o.left⟩).1) E p
  simp only [Cover.Lengths.gaussValueMap, ← HodgeMetricFramesVote.toMap_eq, e, Matrix.map_apply, Matrix.of_apply] at x
  obtain ⟨int, x⟩ := x
  replace int {M t} (l : M ≤ ball t) : (Y.gauss.onJets E f).act M ≤ ball t := by simpa using FilledFibreForms.diag_le_ball int l
  rw [show (Bop.val (Y.gauss.value f)).left _ = (Y.gauss.onJets E f).right Unit by ext; simp [diag_apply], act_right, Lax.map_left, left_unit,
    ← dep_eq (by grw [int (lat_le_ball _), ball_right]), dep_right] at x
  have y := ℓ.fam.reads.weighs.colength p E
  simp only [left_unit, dep_right, dep_top, dep_ball p.le, Nat.card_unique, Nat.cast_one, one_mul] at x y
  have z := Y.gauss.mean.mono (f := fun y => θ * exc ⊤ (B y)) (g := fun y => dep θ (f y).lattice (sub (B y)) + b * (θ - lenIn 0 θ (f y))) fun y => by
    have a := dep_pad (A := ⊥) (M := (f y).lattice) p.le (ℓ.fam.on y) (Lies.act (lies_ball ..) (o.right y))
    have k := dep_le_card p.le (f y).lattice (sub ⊥)
    rw [show dep θ (f y).lattice (sub ⊥) = lenIn 0 θ (f y) by simp [dep, lenIn]] at a k
    simp only [bot_sup_eq, pow_unit, Nat.card_unique, Nat.cast_one, mul_one] at a k
    nlinarith [ℓ.corank y]
  rw [Weight.map_add, Weight.const_mul (c := b), Weight.map_sub, PairedFactors.mean_const] at z
  have keep : (Y.gauss.onJets E f).image ((value Y B).pow _) ≤ (value Y B).pow _ :=
    ℓ.fam.reads.stable ⟨⟨_, h.mem⟩, o.left⟩ fun y => On.indep (o.right y) (ℓ.fam.on y) disjoint_compl_left
  replace x : _ = rk (Y.frame E) * Y.gauss.mean fun y => dep θ (f y).lattice (sub (B y)) := x
  rw [← dep_inf_ball, ← lat] at y
  have m := i.trans (lat_le_ball _); have j := lat_le_ball (Y.gauss.jets E)
  generalize (value Y B).pow (Fin (Y.dim E)) = C, Y.gauss.onJets E f = a, lat (Y.gauss.jets E) = J at *
  have le : dep θ (a.act J) (a.act M ⊔ sub C) ≤ dep θ J (M ⊔ sub C) := by
    rw [dep_act (int le_rfl) j]; exact dep_mono le_rfl (act_le_iff.1 (by grw [act_sup, act_sub, keep]; exact le_sup_right))
  have := rk_nonneg (Y.frame E)
  rw [Frames.List.length]
  linear_combination le + dep_split (θ := θ) (act_mono a i) (int m) (sub C) - dep_split (θ := θ) i m (sub C) - x + y + rk (Y.frame E) * z

theorem Far.gauss_length_on_thin_fibre (W : Far X σ l) (𝒦 : Kernels X σ) (u₀ : u.Pos) (le : u ≤ v) (pos : 0 < ε) : ∀ᶠ θ in l, ∀ f, Y.gauss.Integral (σ.div (v - u)) f → Off Y.sites f →
    ∀ᶠ ψ in X.G.thin, σ.unit Y * ψ.area * (Y.gauss.length 0 θ f - θ * ε) ≤ Y.gauss.mean fun y => dep θ ((Y.act (σ.div u) (σ.div v) f).act (ball 0)) (sub (𝒦.Z v ψ y)) := by
  obtain ⟨e, e₀, -, small, lt⟩ := exists_small u₀ 3 pos
  obtain ⟨z, z₀, b, b₀, Θ, large, W⟩ := W (v + v + 1) e e₀
  filter_upwards [large] with θ m f int o
  have form : (σ.chart Y).IsForm (v - u) f := ⟨Y.integral_iff.1 int, o⟩
  obtain ⟨S, s, dS, on⟩ := exists_sites fun _ : Unit => form
  obtain ⟨U, B, w, ℓ, d, vol, W⟩ := W _ (Y.countable.union s)
  obtain ⟨θ₀, full⟩ := W θ m
  have acts := PairedFactors.acts form (add_sub_cancel u v)
  have lt' i := (lt i).trans_le (le i)
  filter_upwards [𝒦.le_fibres ℓ lt' (u₀.mono le) z₀ b₀ θ₀ vol (full v lt') s dS d (PairedFactors.act_le form (add_sub_cancel u v)) (Lies.act (lies_ball ..) (acts.on (on ())))] with ψ x
  rw [Y.gauss.act_jet acts] at x
  have y := le_dep_act ℓ int (fun y => On.compl (on () y) (by sites)) θ₀ (σ.jet_le (Y := Y) u (σ.div z))
  replace full := (full u lt).trans (show _ ≤ dep θ ((Y.gauss.jet (σ.div u) (σ.div z)).act (ball 0)) (sub ((value Y B).pow _)) by
    rw [probe, ball_product, twist_zero, Lax.map_left, left_unit, ← dep_eq (by grw [lat_le_ball, σ.jet_ball, ball_right]), dep_right]
    grw [lat_le_ball]; simp)
  rw [σ.rk_frame X z₀] at x y full
  have c₀ := X.G.vol_pos z₀; have := ψ.area_nonneg; have := σ.unit_pos Y
  exact le_of_mul_le_mul_left (by linear_combination x + ψ.area * (y + full + σ.unit Y * X.G.vol z * b * θ * small)) (mul_pos c₀ b₀)

end SteinbergForms.Canonical.Folding

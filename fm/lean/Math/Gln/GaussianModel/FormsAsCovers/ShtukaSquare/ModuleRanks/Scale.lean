import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.GenericFibreSheaves
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.KernelFormula.Hypotheses
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Smooth.ShtukaSquare

noncomputable section
set_option maxHeartbeats 800000
namespace FormsAsCovers.Blur.ModuleRanks.Setup
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology FormsAsCovers.Blur.True Diagonal
open QuaternionForms (Gauge consts)
open Grand.Variety (late ev od)
open scoped ENNReal NNReal
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] (c : Setup L n) {Λ : Type} [Ring Λ]

structure Cell where
  {m : ℕ}
  𝓒 : Cells n c.𝔎 (c.ℒ m)
  {K : Image.Space₂ c.square.sec}
  (ρ κ : ℝ)
  C : ℚ
  ρ_pos : 0 < ρ
  C_pos : 0 < C
  sharp : c.square.IsSharp K (𝓒.set ⊥) ρ κ
  thin : c.square.HasThinLayers K (𝓒.set ⊥)
  small : ∃ C₀ ≤ (C : ℝ), 𝓒.IsSmall c.square C₀
  dense (g : c.𝔎) (l : c.ℒ m) : ∃ h, g⁻¹ * c.incl h ∈ 𝓒.cell l
  same (h : c.H) : (𝓒.label (c.incl h)).1 = c.ι h
  nonempty : 𝓒.E.Nonempty
  near : Subtype.val '' 𝓒.E ⊆ closure c.𝔾
  shrinks : Tendsto (fun l => 𝓒.label '' 𝓒.cell l) atTop (𝓝 1).smallSets

def small : Filter c.Cell := (𝓝 1).comap Cell.κ ⊓ (𝓝 1).smallSets.comap fun κ => κ.𝓒.set ⊥

theorem IsThick.neBot {c : Setup L n} (h : c.IsThick) : c.small.NeBot := inf_neBot_iff.2 fun _ ⟨_, x, i⟩ _ ⟨_, y, j⟩ => by
  obtain ⟨U, m, y⟩ := eventually_smallSets.1 y
  obtain ⟨κ, lt, x, pos⟩ := (Eventually.and x (eventually_gt_nhds one_pos)).exists_lt
  obtain ⟨K, generic, least, β, m', thin⟩ := true_layers c.Q c.mem c.monomials
  obtain ⟨β', m'', sharp⟩ := Square.exists_isSharp generic least (isPure c.Q c.mem) c.monomials ⟨pos, lt⟩
  obtain ⟨_, 𝓒, sub, ⟨W, w, wide⟩, dense, same, ne, near, shrinks, C, small⟩ := c.cells _ (inter_mem m (inter_mem m' m''))
  simp only [Set.subset_inter_iff] at sub
  obtain ⟨ρ, sharp⟩ := sharp _ sub.2.2
  obtain ⟨t, pt, μ, pμ, thick⟩ := h W w
  obtain ⟨C', lt⟩ := exists_rat_gt C
  exact ⟨⟨𝓒, ρ, κ, C', sharp.pos pos ⟨t, pt, μ, pμ, thick.mono fun _ l => l.trans (Square.length_mono wide le_rfl le_rfl)⟩, Rat.cast_pos.1 (small.nonneg.trans_lt lt), sharp,
    (thin _ sub.2.1).1, ⟨C, lt.le, small⟩, dense, same, ne, near, shrinks⟩, i x, j (y _ sub.1)⟩

structure Direct where
  {ν : ℝ}
  {τ : ℚ}
  {𝓢 : Graded (ℚ × ℚ) c.square.R}
  {Φ : ℚ × ℚ → ℚ × ℚ → c.square.R → c.R}
  is : IsDirect c.Q c.mem true ν τ 𝓢 Φ

def directs : Filter c.Direct := atTop.comap Direct.τ ⊓ c.square.graded.large.comap Direct.𝓢

abbrev fst : c.R →ₒ c.square.R := c.square.fst

abbrev move (g : c.𝔾) (e : ℚ) (N : SubquotientModule₂ ℚ c.R Λ) : SubquotientModule₂ ℚ c.R Λ := N.along (· - e) (c.act g)

abbrev out (s : {s : ℚ // 0 < s}) (T : ℚ) (X : SubquotientModule₂ (ℚ × ℚ) c.square.R Λ) : SubquotientModule₂ ℚ c.R Λ := (X.slice c.fst (T * s)).along (· * s.1) (c.flow s).inv

def IsLow (𝓡 : Graded ℚ c.R) (G : Gauge Λ) (w : ℚ) (N : SubquotientModule₂ ℚ c.R Λ) : Prop := ∃ 𝒢 m, (∀ g ∈ 𝒢, g ∈ Set.Icc 0 w) ∧ N.Thick 𝓡 G c.Y 𝒢 m

variable {c} (κ : c.Cell) (s : {s : ℚ // 0 < s}) (φ : c.Direct) {𝓡 𝓡₀ : Graded ℚ c.R} {G : Gauge Λ} {N : SubquotientModule₂ ℚ c.R Λ} {ρ : SubquotientModule₂ ℚ c.R Λ → ℝ≥0∞} {w w' T : ℚ}

abbrev Direct.box (N : SubquotientModule₂ ℚ c.R Λ) : SubquotientModule₂ (ℚ × ℚ) c.square.R Λ := ((c.flow s).turn N).box φ.Φ

abbrev Cell.eqs (l : c.ℒ κ.m) (i : Fin (κ.𝓒.index l)) : Set ((ℚ × ℚ) × c.square.R) := c.square.eqs φ.𝓢 (κ.𝓒.coset l i)

def Cell.total (ρ : SubquotientModule₂ ℚ c.R Λ → ℝ≥0∞) (T : ℚ) (N : SubquotientModule₂ ℚ c.R Λ) (l : c.ℒ κ.m) : ℝ≥0∞ := ∑ i, ρ (c.out s T ((φ.box s N).cut (κ.eqs φ l i)))

def Cell.rank : ℝ≥0 := (κ.ρ * φ.ν / c.square.vol).toNNReal

theorem Cell.rank_pos : 0 < κ.rank φ := Real.toNNReal_pos.2 (div_pos (mul_pos κ.ρ_pos φ.is.comes.pos) c.square.vol_pos)

theorem Cell.isLabelled : Formula.IsLabelled c.Q c.mem κ.𝓒 c.ι ((frank n * frank n : ℕ) + 2) :=
  { dense := ⟨_, κ.dense, κ.same⟩, hom := c.uniform', pos := by positivity, small := κ.small.imp fun _ => And.right, settles := c.settles }

theorem Cell.isIdeal (l i) : φ.𝓢.IsIdeal (κ.eqs φ l i) := ⟨fun _ => And.left, fun {a f p} m k =>
  ⟨(a + p.1, f * p.2), ⟨φ.𝓢.mul_mem m k.1, k.2.mul_left (c.square.poly_mem (φ.is.le _ m))⟩, 1, φ.𝓢.one_mem' _, (mul_one _).symm⟩⟩

theorem tendsto_scale {b : ℚ} (p : 0 < b) : Tendsto (fun s : {s : ℚ // 0 < s} => b * s) atTop atTop :=
  ((tendsto_Ioi_atTop (a := (0 : ℚ))).1 tendsto_id).const_mul_atTop p

theorem directs_top (τ : ℚ) : ∀ᶠ φ in c.directs, τ ≤ φ.τ := mem_inf_of_left ((eventually_ge_atTop τ).comap _)

theorem directs_ring {p : _ → Prop} (h : ∀ᶠ 𝓢 in c.square.graded.large, p 𝓢) : ∀ᶠ φ in c.directs, p φ.𝓢 := mem_inf_of_right (h.comap _)

theorem fst_mem {a x} (m : x ∈ (sections c.R).sec a) : c.fst x ∈ c.square.graded.sec (a, 0) := by simpa [Square.graded] using! (c.Q.mem_sec₁ c.mem m).1

theorem snd_mem {a x} (m : x ∈ (sections c.R).sec a) : c.square.snd x ∈ c.square.graded.sec (0, a) := by simpa [Square.graded] using! (c.Q.mem_sec₁ c.mem m).2

variable (c) in
def scaled (𝓡 : Graded ℚ c.R) : Graded ℚ c.R := 𝓡.comap (.mulRight s.1⁻¹) (c.flow s).hom.toRingHom

theorem scaled_le (h : 𝓡 ≤ sections c.R) : c.scaled s 𝓡 ≤ sections c.R := fun _ _ m => (c.flow s).mem_rat.1 (h _ m)

theorem inv_mem_scaled {a x} : (c.flow s).inv x ∈ (c.scaled s 𝓡).sec (a * s) ↔ x ∈ 𝓡.sec a :=
  iff_of_eq (congrArg₂ (· ∈ 𝓡.sec ·) ((c.flow s).right x) (mul_inv_cancel_right₀ s.2.ne' a))

theorem countable_scaled (h : 𝓡.all.Countable) : (c.scaled s 𝓡).all.Countable :=
  h.preimage ((mul_left_injective₀ (inv_ne_zero s.2.ne')).prodMap (Function.LeftInverse.injective (c.flow s).left))

theorem large_scaled {p : _ → Prop} (h : ∀ᶠ 𝓡 in (sections c.R).large, p 𝓡) : ∀ᶠ 𝓡 in (sections c.R).large, p (c.scaled s 𝓡) :=
  let ⟨_, sub, count, h⟩ := Graded.eventually_large.1 h
  (Graded.eventually_subset ((c.flow s).image_subset sub) (count.image _)).mono fun _ l => h _ (Set.image_subset_iff.1 l)

theorem Direct.large : ∀ᶠ 𝓡 in (sections c.R).large, φ.𝓢.all.Countable → φ.𝓢.Maps 𝓡 Prod.snd φ.Φ := eventually_imp_distrib_left.2 fun h =>
  (eventually_countable_forall.2 fun a => eventually_countable_forall.2 fun b => (eventually_countable_ball (h.preimage (Prod.mk_right_injective (b - a)))).2
    fun _ m => Graded.eventually_mem (φ.is.mem_sec m)).mono fun _ h => ⟨φ.is.isRep, h _ _ _⟩

abbrev Direct.Into (𝓡 : Graded ℚ c.R) : Prop := φ.𝓢.Maps (c.scaled s 𝓡) Prod.snd φ.Φ

abbrev Direct.From (𝓡 : Graded ℚ c.R) : Prop := onto c.Q c.mem true (c.scaled s 𝓡).all ⊆ φ.𝓢.all

theorem onto_subset (le : 𝓡 ≤ sections c.R) : onto c.Q c.mem true 𝓡.all ⊆ c.square.graded.all := by rintro _ ⟨⟨a, x⟩, m, rfl⟩; exact fst_mem (a := a) (x := x) (le _ m)

theorem directs_from (le : 𝓡 ≤ sections c.R) (h : 𝓡.all.Countable) : ∀ᶠ φ in c.directs, φ.From s 𝓡 :=
  directs_ring (Graded.eventually_subset (onto_subset (scaled_le s le)) ((countable_scaled s h).image _))

variable {s φ}

theorem Direct.Into.maps (h : φ.Into s 𝓡) : φ.𝓢.Maps 𝓡 (·.2 / s.1) fun a b f => (c.flow s).hom (φ.Φ a b f) :=
  ⟨h.1.map (c.flow s).hom.toRingHom, fun {a b _} m => sub_div b.2 a.2 s.1 ▸ h.mem m⟩

theorem Direct.From.maps (h : φ.From s 𝓡) (T : ℚ) : 𝓡.Maps φ.𝓢 (· * s.1, T * s) fun _ _ x => c.fst ((c.flow s).inv x) :=
  Graded.maps_hom (c.fst.comp (c.flow s).inv) fun {a b x} m => by
    rw [Prod.mk_sub_mk, sub_self, ← sub_mul]; exact h ⟨((b - a) * s, (c.flow s).inv x), (inv_mem_scaled s (𝓡 := 𝓡)).2 m, rfl⟩

theorem Cell.isFirm (r : IsFirm 𝓡₀ G ρ) (f : φ.From s 𝓡₀) (i : φ.Into s 𝓡) (T l) : IsFirm 𝓡 G (κ.total s φ ρ T · l) :=
  isFirm_sum _ fun j => ((r.pull (f.maps T)).cut (κ.isIdeal φ l j)).pull i.maps

namespace IsLow

theorem toOver : c.IsLow 𝓡 G w N → N.Over 𝓡 | ⟨_, _, _, h⟩ => h.1

theorem mono (le : 𝓡₀ ≤ 𝓡) (l : w ≤ w') : c.IsLow 𝓡 G w N → c.IsLow 𝓡₀ G w' N | ⟨_, _, k, h⟩ => ⟨_, _, fun g m => ⟨(k g m).1, (k g m).2.trans l⟩, h.mono le⟩

theorem quot {A} (st : N.Stable 𝓡 A) : c.IsLow 𝓡 G w N → c.IsLow 𝓡 G w (N.quot A) | ⟨_, _, k, h⟩ => ⟨_, _, k, h.quot st⟩

theorem covers {N'} (st : N.Covers N' 𝓡 G) : c.IsLow 𝓡 G w N → c.IsLow 𝓡 G w N' | ⟨_, _, k, h⟩ => ⟨_, _, k, st.thick h⟩

theorem twist {e} (p : 0 ≤ e) (l : w + e ≤ w') : c.IsLow 𝓡 G w N → c.IsLow 𝓡 G w' (N.twist e)
  | ⟨_, _, k, h⟩ => ⟨_, _, Finset.forall_mem_image.2 fun g m => ⟨add_nonneg (k g m).1 p, by linarith [(k g m).2]⟩, h.twist e⟩

theorem turn (σ : Symmetry c.Y (2 * frank n - 2)) (le : 𝓡₀ ≤ sections c.R) (sub : σ.image 𝓡₀.all ⊆ 𝓡.all) (l : w * σ.c ≤ w') : c.IsLow 𝓡 G w N → c.IsLow 𝓡₀ G w' (σ.turn N)
  | ⟨_, _, k, h⟩ => ⟨_, _, Finset.forall_mem_image.2 fun g m => ⟨mul_nonneg (k g m).1 σ.pos.le, (mul_le_mul_of_nonneg_right (k g m).2 σ.pos.le).trans l⟩, σ.thick h le sub⟩

theorem flow (le : 𝓡 ≤ sections c.R) (l : w * s ≤ w') : c.IsLow 𝓡 G w N → c.IsLow (c.scaled s 𝓡) G w' ((c.flow s).turn N) :=
  turn _ (scaled_le s le) (Set.image_subset_iff.2 fun _ => id) l

theorem back (le : 𝓡 ≤ sections c.R) (l : w ≤ w' * s) (h : c.IsLow (c.scaled s 𝓡) G w N) : c.IsLow 𝓡 G w' (N.along (· * s.1) (c.flow s).inv) := by
  refine (congrArg (fun p => c.IsLow 𝓡 G w' (N.along p (c.flow s).inv)) (funext (div_inv_eq_mul · s.1))).mp
    (h.turn (c.flow ⟨_, inv_pos.2 s.2⟩) le (Set.image_subset_iff.2 fun p m => ?_) ((div_le_iff₀ s.2).2 l))
  exact (congrArg (_ ∈ (c.scaled s 𝓡).sec ·) (div_inv_eq_mul p.1 s.1)).mpr ((inv_mem_scaled s).2 m)

end IsLow

theorem usual_low {Z b} : ∀ᶠ M in c.usual Z b, c.IsLow M.𝓡 M.G 0 M.N := usual_thick.mono fun _ ⟨_, h⟩ => ⟨_, _, by simp, h⟩

theorem flow_act (s g x) : (c.flow s).hom (c.act g x) = c.act g ((c.flow s).hom x) := by
  obtain ⟨x, rfl⟩ := UltraPower.mk_surjective late x
  change UltraPower.map late _ _ = UltraPower.map late _ (UltraPower.map late _ _)
  simp only [UltraPower.map_mk]
  refine congrArg _ (funext fun _ => DFunLike.congr_fun (c.M.cone.ext (φ := (c.M.root s).comp (c.M.acts.hom g)) (ψ := (c.M.acts.hom g).comp (c.M.root s)) (fun a => ?_) fun v => ?_) _)
  · simp only [OpHom.comp_apply, c.M.hom_emb, c.M.root_emb]
    exact congrArg _ (Op.graph_inj.1 (by simp only [graph_ofFEmb]; exact (Sht.act_flow ..).symm))
  simp only [OpHom.comp_apply, c.M.hom_x, c.M.root_x]
  exact congrArg _ (Subtype.ext (smul_comm g.1 ((s.1⁻¹ : ℚ) : ℝ) _).symm)

theorem hom_Θ (s) (t : ℚ) : (c.flow s).hom (c.Θ (t * s : ℚ)) = c.Θ t := by simpa [Symmetry.right, mul_comm (t : ℝ)] using congrArg (c.flow s).hom (c.flow_Θ s 1 t).symm

end FormsAsCovers.Blur.ModuleRanks.Setup

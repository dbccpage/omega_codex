import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickDiagonal.Affine
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickDiagonal.Shift
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickDiagonal.AlmostFlatSample
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Smooth.Defs

noncomputable section
namespace FormsAsCovers.Blur.Diagonal.Square
open Grand GaussianFoundations GaussianFoundations.Laurent Filter Topology
open QuaternionForms hiding red ulim len
open Grand.Variety (late ev od Consts Serves Ambient)
open FormsAsCovers.Blur.True (Tower)
open scoped ENNReal

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] (S : Square L n) {K : Type} [OpField K] [Consts K S.F]

structure Models (X : Tower K S.F late (Fin 2) S.d) : Prop where
  mem {D : ℝ × ℝ} {f : S.R} : f ∈ X.𝒜 ![D.1, D.2] ∧ X.IsSample f → f ∈ S.sec D
  vol_eq : S.vol = X.v
  len_eq {ι ι' : Type} (f : ι → S.R) (g : ι' → S.R) (D : ι → ℝ × ℝ) (E : ι' → ℝ × ℝ) :
    S.G (⨆ j, S.im (f j) (D j)) (⨆ j, S.im (g j) (E j)) = Rk (X.image f fun j => ![(D j).1, (D j).2]) (X.image g fun j => ![(E j).1, (E j).2])

variable {S}

theorem im_one (D) : S.im 1 D = S.Γ D := by ext; simp [im]

theorem affine_nested (roots : S.HasRoots) : Monotone (affine roots).Γ := fun D E l => by
  have := im_le (IsDenom.theta (S := affine roots) (sub_nonneg.2 l)).mem D
  rwa [show (affine roots).theta (E - D) = 1 by simp [theta], im_one, sub_add_cancel] at this

namespace Models
variable {X : Tower K S.F late (Fin 2) S.d} (h : S.Models X) {a b : ℝ}

theorem pos (p : 0 < a) (q : 0 < b) : FormsAsCovers.Blur.True.Pos ![a, b] := Fin.forall_fin_two.2 ⟨p, q⟩

include h

theorem len_one {ι : Type} (f : S.R) (D) (g : ι → S.R) (E : ι → _) :
    S.G (S.im f D) (⨆ j, S.im (g j) (E j)) = Rk (X.im f ![D.1, D.2]) (X.image g fun j => ![(E j).1, (E j).2]) := by
  simpa only [iSup_const, Tower.image_unit] using h.len_eq (fun _ : Unit => f) g (fun _ => D) E

theorem len_bot (f : S.R) (D) : S.G (S.im f D) ⊥ = Rk (X.im f ![D.1, D.2]) ⊥ := by simpa only [Tower.image, iSup_of_empty] using h.len_one f D Empty.elim 0

theorem len (p : 0 ≤ b) : X.len ![a, b] = b ^ S.d * (S.vol * max a 0 ^ S.d) := by simp [Tower.len, h.vol_eq, p]; ring
theorem len' (p : 0 < a) (q : 0 < b) : X.len ![a, b] = S.vol * (a * b) ^ S.d := by rw [h.len q.le, max_eq_left p.le]; ring

variable [NeZero S.d]

theorem solves [Serves K S.F] : S.Solves where
  solve p q z l := by
    rw [h.len_one, ← h.len' p q] at l
    obtain ⟨τ, m, rank, c, k, e⟩ := exists_narrow X (pos p q) z l
    exact ⟨τ, h.mem m, rank, c, fun j => h.mem (k j), e⟩
  rank τ _ _ p q := by rw [h.len_bot, ← h.len' p q]; exact le_Rk_im X τ (pos p q)

set_option maxHeartbeats 800000 in
theorem exists_fibre (roots : S.HasRoots) : ∃ 𝒦 : Fibre (affine roots), 𝒦.Bounds := by
  choose c eq using fun (t : ℝ) (N : ℕ) => UltraPower.mk_surjective late (S.theta (-(t, (N + 1 : ℝ))))
  have pu (N : ℕ) : 0 < (N + 1) ^ S.d := by positivity
  let Γ (t) := far X (fun N => (N + 1) ^ S.d) (c t) fun N => ![t, N + 1]
  have len (t) : Rk (Γ t) ⊥ = .ofReal (S.vol * max t 0 ^ S.d) := Rk_far X pu
    (fun N => eq t N ▸ isUnit_iff_rank.2 (by rw [← mul_one (S.theta _), ← twist_eq, norm_twist, norm_one])) fun N => by rw [h.len (by positivity)]; simp
  have bounds {ι ι' : Type} [Fintype ι] [Fintype ι'] {f : ι → S.R} {g : ι' → S.R} {t : ι → ℝ} {t' : ι' → ℝ} {r : ℝ} (z : 0 ≤ r)
      (l : ∀ᶠ b in atTop, S.G (⨆ j, (affine roots).im (f j) (t j, b)) (⨆ j, (affine roots).im (g j) (t' j, b)) ≤ .ofReal (r * b ^ S.d)) :
      Rk (⨆ j, (Γ (t j)).map (DistribSMul.toLinearMap _ _ (f j))) (⨆ j, (Γ (t' j)).map (DistribSMul.toLinearMap _ _ (g j))) ≤ .ofReal r := by
    obtain ⟨f, rfl⟩ := Model.exists_terms f; obtain ⟨g, rfl⟩ := Model.exists_terms g
    simp only [Γ, map_far]
    refine Rk_far_le X pu z (Eventually.mono (Nat.hyperfilter_le_atTop ((tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).eventually l)) fun N l => ?_)
    simp only [affine_im, h.len_eq, twist_eq, (theta_comm _ _).eq] at l
    simpa only [map_mul, eq, Nat.cast_pow, Nat.cast_succ] using l
  refine ⟨{ Λ := _, G := Rk, Amb := _, Γ, smul_mem := fun {D t s ξ} m k => ?_, len_eq := fun p => by rw [len, max_eq_left p.le]
            eq_bot := fun p => bot_unique (Ambient.saturated_bot (by simp [len, p, NeZero.ne S.d])) }, bounds⟩
  refine Ambient.saturated_lim _ (nonpos_iff_eq_zero.1 (ENNReal.le_of_forall_pos_le_add fun ε p _ => ?_)) (Submodule.mem_map_of_mem (f := DistribSMul.toLinearMap _ _ s) k)
  have := bounds (f := fun _ : Unit => s) (g := fun _ : Unit => 1) (t := fun _ => t) (t' := fun _ => D.1 + t) ε.2 <|
    ((rankLe_shift (S := affine roots) (NeZero.ne S.d) (affine_nested roots) (fun _ : Unit => 1) (fun _ => D.1 + t) (fun _ => D.2) fun _ => 0).2 ε p).mono fun b l => by
      simp only [iSup_const, zero_add, im_one (S := affine roots)] at l ⊢
      exact (S.G.mono_left (im_le (S := affine roots) m (t, b))).trans l
  rw [iSup_const, iSup_const] at this
  exact (Rk.anti_right (Submodule.map_le_iff_le_comap.2 fun ξ m => by simpa)).trans (this.trans (by simp))

theorem isPure [Serves K S.F] : S.IsPure := fun E σ d A D => by
  have e (D) : S.space₂.ideal S.Γ (S.rels A) D = ⨆ p : S.rels A, S.im p.1.2 (D - p.1.1) := iSup_subtype'
  have sub (D) : ⨆ p : S.rels A, S.im p.1.2 (D - p.1.1) ≤ S.Γ D := iSup_le fun p => by simpa using im_le p.2.1 (D - p.1.1)
  have mem {f D₀ D} (m : f ∈ S.eqns A 1 D₀) : S.im f (D - D₀) ≤ ⨆ p : S.rels A, S.im p.1.2 (D - p.1.1) := le_iSup_of_le ⟨(D₀, f), m⟩ le_rfl
  simp only [colength, Image.Space₂.excess, e]
  simp only [Image.Space₂.ideal, iSup_singleton, add_sub_cancel_left, sub_zero]
  change S.G (S.im σ D) _ = S.G (S.im 1 D) _
  rw [im_one]
  refine le_antisymm ((S.G.anti_right ?_).trans (S.G.map_le (S.act σ) ..)) ?_
  · exact (Submodule.map_iSup ..).trans_le (iSup_le fun p => by
      simpa only [add_sub_add_left_eq_sub, im_mul] using mem (D := E + D) ⟨S.mul_mem d.mem p.2.1, p.2.2.mul_left (S.poly_mem d.mem)⟩)
  obtain z | z := em' (FormsAsCovers.Blur.True.Pos ![D.1, D.2])
  · exact (S.G.anti_right bot_le).trans (by rw [← im_one]; simp [h.len_bot, Tower.im, X.Γ_eq_bot z])
  rw [← ENNReal.toReal_le_toReal (ne_top le_rfl) (ne_top (im_le d.mem D))]
  refine le_of_forall_pos_le_add fun ε p => ?_
  obtain ⟨a, ⟨pa, near⟩, below⟩ := FormsAsCovers.Blur.True.exists_below <|
    (FormsAsCovers.Blur.True.isOpen_pos.eventually_mem z).and ((X.continuous_len.tendsto ![D.1, D.2]).eventually_const_lt (sub_lt_self _ (half_pos p)))
  obtain ⟨η, q, l₀, l₁, small⟩ : ∃ η > (0 : ℝ), η < D.1 - a 0 ∧ η < D.2 - a 1 ∧ (X.len (FormsAsCovers.Blur.True.real a) + 1) * η < ε / 2 :=
    ((eventually_lt_nhds (below 0)).and ((eventually_lt_nhds (below 1)).and ((Continuous.tendsto (by fun_prop) 0).eventually_lt_const (by simpa)))).exists_gt
  have mono : Monotone fun s : Finset (S.rels A) => ⨆ p ∈ s, S.im p.1.2 (E + D - p.1.1) := fun _ _ l => biSup_mono fun _ m => l m
  have l := (ENNReal.lt_ofReal_iff_toReal_lt (ne_top (Y := ⨆ p : S.rels A, S.im p.1.2 (E + D - p.1.1)) (im_le d.mem D))).2 (lt_add_of_pos_right _ q)
  have pr := ENNReal.toReal_nonneg (a := S.G (S.im σ D) (⨆ p : S.rels A, S.im p.1.2 (E + D - p.1.1)))
  generalize (S.G (S.im σ D) _).toReal = r at l pr ⊢
  rw [iSup_eq_iSup_finset, S.G.iSup_right (i := ∅) mono.directed_le (ne_top (im_le d.mem D))] at l
  obtain ⟨s, l⟩ := iInf_lt_iff.1 l
  have dθ := IsDenom.theta (S := S) (D := D - ((a 0 : ℝ), (a 1 : ℝ))) ⟨(q.trans l₀).le, (q.trans l₁).le⟩
  have ea : ![(a 0 : ℝ), a 1] = FormsAsCovers.Blur.True.real a := by ext j; fin_cases j <;> rfl
  replace l := (S.G.mono_left (X := S.im (σ * S.theta (D - ((a 0 : ℝ), (a 1 : ℝ)))) (a 0, a 1)) ((im_mul ..).trans_le (Submodule.map_mono
    (by simpa only [sub_add_cancel] using im_le dθ.mem (a 0, a 1))))).trans l.le
  rw [iSup_subtype', h.len_one, ea] at l
  obtain ⟨k, δ, τ, pδ, lδ, sol, big⟩ := exists_flat X (fun j => Rat.cast_pos.1 (pa j)) (by positivity) l q
  have dθ' := IsDenom.theta (S := S) (D := D - ((a 0 : ℝ), (a 1 : ℝ)) - ((δ : ℝ), (δ : ℝ))) (by constructor <;> dsimp <;> linarith)
  have len := h.len_eq τ Empty.elim (fun _ => (δ, δ)) 0
  rw [Tower.image.eq_1 (ι := Empty), iSup_of_empty (ι := Empty), iSup_of_empty (ι := Empty), ← len_theta (D - ((a 0 : ℝ), (a 1 : ℝ)) - ((δ : ℝ), (δ : ℝ))),
    show ![(δ : ℝ), δ] = FormsAsCovers.Blur.True.real (Function.const _ δ) by ext j; fin_cases j <;> rfl, Submodule.map_bot, Submodule.map_iSup] at len
  replace big := (ENNReal.ofReal_le_iff_le_toReal (ne_top (sub D))).1 <| big.trans <| len.ge.trans <| S.G.mono_left <| iSup_le fun j => by
    obtain ⟨m, c, mc, e⟩ := sol j
    have : S.Nearly A 1 0 (τ j) := Fibre.nearly_cancel ((d.mul dθ).move TestsBoundedBy.even) <| Set.mem_of_eq_of_mem (s := S.vanishing A 1) e <|
      sum_mem (S := S.vanishing A 1) fun i _ => (i.1.2.2.move _).mul_right (S.poly_mem (h.mem (mc i)))
    refine (im_mul ..).ge.trans (le_trans (by rw [sub_right_comm, sub_add_cancel, sub_sub_cancel]) (mem ⟨S.mul_mem (D' := (a 0, a 1)) dθ'.mem (h.mem (by rwa [ea])), this.mul_left (theta_poly _)⟩))
  rw [toReal_sub (sub D) le_rfl, ← im_one, h.len_bot, X.im_one, X.Rk_Γ, ENNReal.toReal_ofReal (X.len_nonneg _)]
  linarith

end Models
end FormsAsCovers.Blur.Diagonal.Square

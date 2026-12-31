import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DiagonalPresentation.FreeModuleLattices
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DiagonalPresentation.GenericBasis
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DiagonalPresentation.IdealLengths

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Slow
open GaussianFoundations GaussianFoundations.Laurent Filter Topology Grand FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.Diagonal FormsAsCovers.Blur.Image Square
open QuaternionForms hiding red ulim img
open Grand.Variety (ev od late norm_hom)
open GaussianFoundations.TestsBoundedBy (even odd)
open scoped ENNReal NNReal
open FormsAsCovers.Blur.True (HodgeModel HodgeSquare thetas ground IsScalar Tower termwise_const)
open scoped FormsAsCovers.Blur.True

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Setting L n} {𝔾 : Subgroup (GL (Fin n) 𝔸)} {V : Submodule ℚ (Grand.Test (Fin n) ℝ)}
  {stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V} {A₀ : Set (Op (Sht (matrices L) n))} {M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A₀} {Q : HodgeSquare M}
  [NeZero (2 * frank n - 2)] {γ : ℕ → V} {mem : ∀ i, (γ i).1 ∈ thetas n}
local notation "𝕊" => Q.square mem
set_option quotPrecheck false in
local notation "𝕂" => Op (ground 𝓖).k.lin
local notation "𝔽" => Op (Sht (matrices L) n)
set_option maxHeartbeats 800000
open Layer (idealInDegree img gens deg)
open Ambient (self)

variable {ι κ : Type} {A : Set (Label n)} {θ : ℝ} {j : ℕ} {D D' e e' t T τ B : ℚ} {δ Δ : ℝ≥0∞}
local notation "Sec" => Graded.sec (sections M.X.Lim)
local notation "𝕐" => M.X.geometry.toSpace

theorem len_Γ (t : ℝ) : (𝕐).G ((𝕐).Γ t) ⊥ = .ofReal (M.X.tower.v * max t 0 ^ (2 * frank n - 2)) := (M.X.tower.Rk_Γ _).trans (by simp [Tower.len])

theorem macaulay {C r : ℝ} (hom : M.X.geometry.Uniform (ℕ → 𝔾) C) {𝔰} (sub : 𝔰 ⊆ (𝕊).graded.all) (fin : 𝔰.Finite) (pB : 0 < B) (pT : 0 ≤ T) (pt : 0 < t) (le : C * B ≤ t)
    (count : (𝕊).space₂.excess {(0, 1)} (gens 𝔰) (B, T) < .ofReal r * (𝕐).G ((𝕐).Γ B) ⊥) : (𝕊).space₂.excess {(0, 1)} (gens 𝔰) (t, T) ≤ .ofReal r * (𝕐).G ((𝕐).Γ t) ⊥ := by
  obtain ⟨ν, pν, small⟩ := exists_pos_mul_lt one_pos ((T : ℝ) ^ (2 * frank n - 2))
  obtain ⟨Φ, h⟩ := exists_direct (Q := Q) (mem := mem) false pν pT (mul_comm ν _ ▸ small) sub fin.countable
  replace sub := Set.subset_union_left.trans (Graded.subset_closure (F := 𝔰 ∪ onto Q mem (!false) (sections M.X.Lim).all))
  generalize Graded.closure (𝔰 ∪ _) = 𝓢 at h sub
  have one : {(0, 1)} ⊆ 𝓢.all := Set.singleton_subset_iff.2 𝓢.one_mem
  have len (t : ℚ) : _ = _ * (𝕊).space₂.excess {(0, 1)} (gens 𝔰) (t, T) := (Layer.excess_idealInDegree_image h le_rfl one sub t).trans (by rw [gens, Set.image_singleton, Prod.map, map_zero]; rfl)
  have p := div_pos pν M.X.tower.v_pos
  rw [← ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 p).ne' ENNReal.ofReal_ne_top, ← len, ← mul_assoc, ← ENNReal.ofReal_mul p.le]
  rw [← ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_pos.2 p).ne' ENNReal.ofReal_ne_top, ← len, ← mul_assoc, ← ENNReal.ofReal_mul p.le, ← ENNReal.ofReal_toReal ((𝕐).finite B),
    ← ENNReal.ofReal_mul' ENNReal.toReal_nonneg] at count
  refine ENNReal.le_of_forall_pos_le_add fun ε pε _ => ?_
  obtain ⟨I, _, _, g, _, rfl, K, _, u, few, -, cert⟩ := Layer.exists_certificate_kleiman (M.X.symmetric 𝔾).1 (M.X.symmetric 𝔾).2 (C := C) hom (Rat.cast_pos.2 pB) (𝓣 := {t}) (w := 0) (T₀ := B) (by simpa)
    (A := fun _ : Unit => img false Φ T {(0, 1)}) (B := fun _ => img false Φ T 𝔰) (by simp) (fun _ => (Set.finite_singleton _).image _) (fun _ => fin.image _)
    (fun _ p m => have e : p.1 = 0 := (by obtain ⟨_, rfl, rfl⟩ := m; rfl); ⟨e, e ▸ Layer.img_mem (t := T) h one p m⟩)
    (fun _ => Layer.img_mem h sub) ((Fintype.sum_unique _).trans_lt count) (NNReal.coe_pos.2 pε)
  have cols (Z) : (𝕐).G (Layer.cols 𝕐 u (t - (0 : ℚ)) ⊔ Z) Z ≤ (Finset.univ (α := K)).card • (𝕐).G ((𝕐).Γ (t - (0 : ℚ))) ⊥ := ((𝕐).G.sup_self ..).trans_le (((𝕐).G.iSup_le_sum ..).trans
    (Finset.sum_le_card_nsmul _ _ _ fun _ _ => ((𝕐).G.anti_right (by simp)).trans ((𝕐).G.map_le _ _ ⊥)))
  have := near_trans (cert t (Finset.mem_singleton_self t)) (cols _)
  simp only [Layer.directSumIdeal, Gauge.pi, Layer.excess_idealInDegree_smul (M.X.symmetric 𝔾).1 (M.X.symmetric 𝔾).2 _ (Layer.img_mem h one) (Layer.img_mem h sub), Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    Fintype.card_prod, Fintype.card_unit, mul_one, Rat.cast_zero, sub_zero, ENNReal.ofReal_coe_nnreal] at this
  grw [few, mul_assoc, ← mul_add, add_comm] at this
  exact (ENNReal.mul_le_mul_iff_right (by simp) (by simp)).1 this

variable (ϑ : Powers M.X.Lim)

theorem exists_projection {𝔞 : Set (ℚ × M.X.Lim)} (fin : 𝔞.Finite) (m : ∀ p ∈ 𝔞, p.2 ∈ Sec p.1 ∧ Lies aside p.2) {u} (const : u ∈ consts M.X.Lim) (lies : Lies aside u)
    (large : ∀ᶠ T : ℚ in atTop, (𝕐).G ((𝕐).Γ T) ⊥ / (j + 1) ≤ (𝕐).G ((𝕐).im u T) (idealInDegree 𝕐 𝔞 T)) : ∃ (E : Fin (j + 1) → Fin (j + 1) → M.X.Lim) (L : M.X.Lim), Hall.IsUnits E ∧
      (∀ a b, E a b ∈ consts M.X.Lim ∧ Lies aside (E a b)) ∧ Lies aside L ∧ E 0 0 * L = L ∧ L * (u * E 0 0) = E 0 0 ∧ ∀ p ∈ 𝔞, L * p.2 = 0 := by
  have := fin.fintype
  obtain ⟨d, top, pd⟩ := ((eventually_all.2 fun p : 𝔞 => eventually_gt_atTop p.1.1).and (eventually_ge_atTop 0)).exists
  choose s ms scalar using fun p => exists_scalar (M := M) (sub_pos.2 (top p))
  let κ := Variety.emb (UltraPower 𝕂 late) M.X.Lim
  obtain ⟨c, row⟩ := exists_row κ (fun _ => id) fun p : 𝔞 => p.1.2 * s p
  have mc (p) : s p * κ (c p) ∈ Sec (d - p.1.1) := mul_const_mem (ms p) ⟨_, rfl⟩
  obtain ⟨E, L, units, a, b, kills⟩ := exists_basis κ (fun _ => id) (j := j) (g := ∑ p : 𝔞, p.1.2 * s p * κ (c p)) (u := u) fun y a b =>
    le_of_powers (d := 2 * frank n - 2) (-d) 0 <| by
      filter_upwards [large, eventually_ge_atTop d, eventually_ge_atTop 0] with T large l p
      have sub : idealInDegree 𝕐 𝔞 T ≤ (𝕐).Γ T := iSup₂_le fun p k => ((𝕐).im_le (m p k).1 _).trans (by simp)
      have sub' : (𝕐).im u T ≤ (𝕐).Γ T := ((𝕐).im_le (Blur.const_mem const) _).trans (by simp)
      have one := M.X.geometry.len_le_rank (sup_le sub sub')
        (sup_le (iSup₂_le fun p m => M.X.geometry.im_le_of_dvd (a.trans ((scalar _).1.dvd_mul_right.1 (row ⟨p, m⟩)))) (M.X.geometry.im_le_of_dvd b))
      have two := (M.X.geometry.le_len_im (w := d) (sum_mem (t := .univ) (f := fun p : 𝔞 => p.1.2 * s p * κ (c p)) fun p _ => by
        simpa only [add_sub_cancel, mul_assoc] using! Graded.mul_mem _ (m _ p.2).1 (mc p)) (T - d)).trans (ENNReal.toReal_mono ((𝕐).ne_top sub) ((𝕐).G.mono_left (by
          rintro _ ⟨ξ, x, rfl⟩
          exact Set.mem_of_eq_of_mem Finset.sum_smul (Submodule.sum_mem _ fun p _ => Submodule.mem_iSup_of_mem p.1 (Submodule.mem_iSup_of_mem p.2
            ⟨_, by simpa using (𝕐).smul_mem (mc p) x, (smul_smul p.1.2 (s p * κ (c p)) ξ).trans (by rw [mul_assoc])⟩)))))
      replace large := ENNReal.toReal_mono ((𝕐).ne_top sub') large
      rw [Space.len, Gauge.sup_left, sup_bot_eq, add_comm, ENNReal.toReal_add ((𝕐).ne_top sub') ((𝕐).ne_top sub)] at one
      replace one := (add_le_add large two).trans one
      have pv := M.X.tower.v_pos; replace l := sub_nonneg.2 (Rat.cast_le (K := ℝ) |>.2 l)
      have : (T - d : ℝ) ^ (2 * frank n - 2) * (j + 1 : ℝ)⁻¹ * M.X.tower.v ≤ T ^ (2 * frank n - 2) * (j + 1 : ℝ)⁻¹ * M.X.tower.v := by gcongr; simpa using pd
      simp only [ENNReal.toReal_div, show ((𝕐).G ((𝕐).Γ T) ⊥).toReal = _ from M.X.len_eq T, M.X.len_eq, Tower.len, Fintype.prod_unique, Function.const, max_eq_left l, max_eq_left (Rat.cast_nonneg (K := ℝ) |>.2 p),
        show (j + 1 : ℝ≥0∞).toReal = j + 1 by norm_cast, div_eq_mul_inv _ (j + 1 : ℝ)] at one
      exact le_of_mul_le_mul_left (by rw [add_zero, ← sub_eq_add_neg]; linarith) pv
  obtain ⟨J, fix, inside⟩ := exists_inside (R := M.X.Lim) (x := fun p : Option 𝔞 => p.elim u (·.1.2)) (lies_pi.2 (Option.rec lies fun p => (m _ p.2).2)) (by simp [aside])
  replace fix (p : Option 𝔞) : moveHom J _ = _ := (map_move J (fun f : _ → M.X.Lim => f p) (fun _ _ => rfl) _).symm.trans (congrFun fix p)
  refine ⟨_, moveHom J L, map_units units ((moveHom J).comp κ.toRingHom), fun _ _ => ⟨Fixed.move_const J ⟨_, rfl⟩, inside _⟩, inside _, (map_mul (moveHom J) ..).symm.trans (congrArg _ a), ?_, fun p m => ?_⟩
  · simpa only [map_mul, show moveHom J u = u from fix none, mul_assoc] using! congrArg (moveHom J) b
  obtain ⟨z, e⟩ := (scalar _).1.dvd_mul_right.1 (row ⟨p, m⟩)
  rw [← show moveHom J p.2 = p.2 from fix (some ⟨p, m⟩), ← map_mul, show p.2 = _ from e, ← mul_assoc, kills, zero_mul, map_zero]

theorem excess_low {S : Square L n} {𝔞 𝔟 : Gens S.R} {D E u} (m : u ∈ S.sec (E - D)) (c : ∀ f, Commute u f) :
    S.space₂.excess (𝔞.mul {(E - D, u)}) (𝔟.mul {(E - D, u)} ∪ deep S A θ) E ≤ S.space₂.excess 𝔞 (𝔟 ∪ deep S A θ) D := by
  have e (𝔞) := S.space₂.ideal_mul_comm (𝔞 := 𝔞) (fun _ _ => c _) S.Γ (E - D) D
  simp only [sub_add_cancel] at e
  refine le_trans (S.G.mono (e 𝔞).le ((e _).ge.trans (S.space₂.ideal_mono (Set.image2_union_left.trans_subset (Set.union_subset_union_right _ ?_))))) (S.G.map_le ..)
  rintro _ ⟨p, k, _, rfl, rfl⟩; exact ⟨S.mul_mem k.1 m, k.2.mul_right (S.poly_mem m)⟩

theorem excess_high {S : Square L n} {𝔞 𝔟 : Gens S.R} {D E u} (m : u ∈ S.sec D) : S.space₂.excess (𝔞.mul {(D, u)}) (𝔟 ∪ deep S A θ) E ≤ S.space₂.excess 𝔞 (deep S A θ) E :=
  S.G.mono (S.space₂.isSub_Γ.ideal_mul_le (Set.singleton_subset_iff.2 m)) (S.space₂.ideal_mono Set.subset_union_right)

variable (Q mem) in
structure Extension (μ : ScaledLengthModel M.X) where
  𝓢 : Graded (ℚ × ℚ) (𝕊).R
  Φ : ℚ × ℚ → ℚ × ℚ → (𝕊).R → M.X.Lim
  is : IsDirect Q mem true μ.ν μ.τ 𝓢 Φ
  fst {s : M.X.Lim} {D : ℚ} : s ∈ μ.𝓡.sec D → (𝕊).fst s ∈ 𝓢.sec (D, 0)
  snd {s : M.X.Lim} {D : ℚ} : s ∈ Sec D → (𝕊).snd s ∈ 𝓢.sec (0, D)
  eq (a b T : ℚ) : ∀ s ∈ μ.𝓡.sec (b - a), Φ (a, T) (b, T) ((𝕊).fst s) = μ.π a b s

theorem exists_extension (μ : ScaledLengthModel M.X) {𝔣} (sub : 𝔣 ⊆ (𝕊).graded.all) (count : 𝔣.Countable) : ∃ φ : Extension Q mem μ, 𝔣 ⊆ φ.𝓢.all :=
  let ⟨Φ, h, e⟩ := μ.is.exists_direct (Q := Q) (mem := mem) true sub count
  have all := Graded.subset_closure (F := onto Q mem true μ.𝓡.all ∪ 𝔣 ∪ onto Q mem false (sections M.X.Lim).all)
  ⟨⟨_, Φ, h, fun {s D} m => @all ((D, 0), _) (.inl (.inl ⟨(D, s), m, rfl⟩)), fun {s D} m => @all ((0, D), _) (.inr ⟨(D, s), m, rfl⟩), e⟩, fun _ m => all (.inl (.inr m))⟩

namespace Extension
variable {μ : ScaledLengthModel M.X} (φ : Extension Q mem μ) {f g : (Q.square mem).R} {x y : ℚ → M.X.Lim} {q s : M.X.Lim}

structure Has (D e : ℚ) (f : (𝕊).R) (x : ℚ → M.X.Lim) : Prop where
  mem : f ∈ φ.𝓢.sec (D, e)
  eq (t T : ℚ) : φ.Φ (t - D, T - e) (t, T) f = x t

theorem has_fst (m : q ∈ μ.𝓡.sec D) : φ.Has D 0 ((𝕊).fst q) fun t => μ.π (t - D) t q := ⟨φ.fst m, fun t T => by rw [sub_zero]; exact φ.eq _ _ _ _ (by rwa [sub_sub_cancel])⟩

theorem has_one : φ.Has 0 0 1 fun t => μ.π t t 1 := by simpa only [sub_zero] using! (congrArg (φ.Has 0 0 · _) (map_one (𝕊).fst)).mp (φ.has_fst μ.𝓡.one_mem)

theorem has_snd (m : s ∈ Sec e) : φ.Has 0 e ((𝕊).snd s) fun t => ev s * μ.π t t 1 := ⟨φ.snd m, fun t T =>
  (φ.is.other (s := s) (a := (t - 0, T - e)) (b := (t, T)) (by rw [Prod.mk_sub_mk, sub_sub_cancel, sub_sub_cancel]; exact φ.snd m) (sub_zero t)).trans (congrArg _ (by simpa only [sub_zero] using φ.has_one.2 t (T - e)))⟩

variable {φ}

namespace Has

theorem congr (h : φ.Has D e f x) (k : ∀ t, x t = y t) (a : D = D' := by ring) (b : e = e' := by ring) : φ.Has D' e' f y := a ▸ b ▸ funext k ▸ h

theorem mem' (h : φ.Has D e f x) (t T) : f ∈ φ.𝓢.sec ((t, T) - (t - D, T - e)) := by rw [Prod.mk_sub_mk, sub_sub_cancel, sub_sub_cancel]; exact h.1

theorem mul (h : φ.Has D e f x) (k : φ.Has D' e' g y) : φ.Has (D + D') (e + e') (f * g) fun t => x t * y (t - D) :=
  ⟨φ.𝓢.mul_mem h.1 k.1, fun t T => by rw [← sub_sub, ← sub_sub, φ.is.isRep.mul (h.mem' ..) (k.mem' ..), h.2, k.2]⟩

theorem add (h : φ.Has D e f x) (k : φ.Has D e g y) : φ.Has D e (f + g) (x + y) := ⟨add_mem h.1 k.1, fun t T => by rw [φ.is.isRep.add (h.mem' ..) (k.mem' ..), h.2, k.2]; rfl⟩

theorem sub (h : φ.Has D e f x) (k : φ.Has D e g y) : φ.Has D e (f - g) fun t => x t - y t :=
  ⟨sub_mem h.1 k.1, fun t T => by rw [eq_sub_iff_add_eq, ← k.2 t T, ← φ.is.isRep.add (sub_mem (h.mem' ..) (k.mem' ..)) (k.mem' ..), sub_add_cancel, h.2]⟩

theorem sum [Fintype ι] {f : ι → (𝕊).R} {x : ι → _} (h : ∀ i, φ.Has D e (f i) (x i)) : φ.Has D e (∑ i, f i) fun t => ∑ i, x i t :=
  (Finset.sum_hom_rel (r := φ.Has D e) ⟨zero_mem _, fun _ _ => left_eq_add.1 ((congrArg _ (add_zero 0).symm).trans (φ.is.isRep.add (zero_mem _) (zero_mem _)))⟩
    fun i _ _ => (h i).add).congr fun _ => Finset.sum_apply ..

theorem right (h : φ.Has D e f x) (m : s ∈ Sec e') : φ.Has D (e + e') (f * (𝕊).snd s) (x · * ev s) := (h.mul (φ.has_snd m)).congr fun t => by
  obtain ⟨c, -, e⟩ := μ.is.one_eq (t - D)
  have := (h.mul φ.has_one).2 t 0
  rw [add_zero, add_zero, mul_one, h.2] at this; rw [e, Variety.commute_evenEmbedding_oddEmbedding, ← e, ← mul_assoc, ← this]

theorem left (h : φ.Has D e f x) (m : s ∈ Sec e') : φ.Has D (e + e') ((𝕊).snd s * f) (ev s * x ·) := ((φ.has_snd m).mul h).congr fun t => by
  have := (φ.has_one.mul h).2 t 0
  rw [zero_add, zero_add, one_mul, h.2] at this; rw [mul_assoc, ← this]

end Has

theorem len {D e : ι → ℚ} {D' e' : κ → ℚ} {f : ι → _} {g : κ → _} {x : ι → _} {y : κ → _} {𝔣}
    (h : ∀ i, φ.Has (D i) (e i) (f i) (x i)) (k : ∀ i, φ.Has (D' i) (e' i) (g i) (y i)) (sub : 𝔣 ⊆ φ.𝓢.all) (l : t ≤ μ.τ) (T : ℚ) :
    (𝕐).G (⨆ i, (𝕐).im (x i t) (T - e i : ℚ)) ((⨆ i, (𝕐).im (y i t) (T - e' i : ℚ)) ⊔ idealInDegree 𝕐 (img true φ.Φ t 𝔣) T) =
      .ofReal (μ.ν / M.X.tower.v) * (𝕊).space₂.excess (.range fun i => ((D i, e i), f i)) ((.range fun i => ((D' i, e' i), g i)) ∪ gens 𝔣) (t, T) := by
  have key {ι : Type} {D e : ι → ℚ} {f : ι → _} {x : ι → _} (h : ∀ i, φ.Has (D i) (e i) (f i) (x i)) :
      ⨆ i, (𝕐).im (x i t) (T - e i : ℚ) = idealInDegree 𝕐 (img true φ.Φ t (.range fun i => ((D i, e i), f i))) T := by
    simp only [idealInDegree, img, iSup_image, iSup_range, Rat.cast_sub, ← fun i => (h i).2 t 0]; rfl
  convert Layer.excess_idealInDegree_image φ.is l (A := .range fun i => ((D i, e i), f i)) (B := (.range fun i => ((D' i, e' i), g i)) ∪ 𝔣) (Set.range_subset_iff.2 (h · |>.1))
    (Set.union_subset (Set.range_subset_iff.2 (k · |>.1)) sub) T using 2
  · exact key h
  · simp only [key k, idealInDegree, img, Set.image_union, iSup_union]
  · simp only [gens, Set.image_union, ← Set.range_comp]; rfl

theorem lat_le {D e : ι → ℚ} {D' e' : κ → ℚ} {f : ι → _} {g : κ → _} {x : ι → _} {y : κ → _} {𝔣}
    (h : ∀ i, φ.Has (D i) (e i) (f i) (x i)) (k : ∀ i, φ.Has (D' i) (e' i) (g i) (y i)) (sub : 𝔣 ⊆ φ.𝓢.all) (l : τ ≤ μ.τ)
    (m : ϑ (τ - t) ∈ μ.𝓡.sec (τ - t)) (le : T ≤ B) (fin : (𝕊).space₂.excess (deep 𝕊 A θ) (gens 𝔣) (τ, B) ≤ Δ)
    (small : ∀ u ∈ (𝕊).sec (((τ : ℝ), (B : ℝ)) - ((t : ℝ), (T : ℝ))), (∀ f, Commute u f) → letI 𝔲 : Gens (𝕊).R := {(((τ : ℝ), (B : ℝ)) - ((t : ℝ), (T : ℝ)), u)}
      (𝕊).space₂.excess (.mul (.range fun i => ((D i, e i), f i)) 𝔲) (.mul (.range fun i => ((D' i, e' i), g i)) 𝔲 ∪ deep 𝕊 A θ) (τ, B) ≤ δ) :
    (𝕐).G (⨆ i, (self 𝕐).lat ϑ (self 𝕐).Γ (μ.π t τ (ϑ (τ - t)) * x i t * ϑ (-e i)) (T - e i)) ((⨆ i, (self 𝕐).lat ϑ (self 𝕐).Γ (μ.π t τ (ϑ (τ - t)) * y i t * ϑ (-e' i)) (T - e' i)) ⊔
      Ambient.null ϑ 𝕐 (img true φ.Φ τ 𝔣) B) ≤ .ofReal (μ.ν / M.X.tower.v) * (δ + Δ) := by
  have has := (φ.has_fst m).right (ϑ.mem (sub_nonneg.2 le))
  have comm := (((ϑ.scalar (τ - t)).map (𝕊).fst).mul ((ϑ.scalar (B - T)).map (𝕊).snd)).commute
  replace small := small _ (by simpa [Square.graded] using! φ.is.le _ has.1) comm
  have len := len (fun i => has.mul (h i)) (fun i => has.mul (k i)) sub l B
  replace len := ((𝕐).G.map_le ((self 𝕐).act (ϑ (-B))) ..).trans_eq len
  refine le_trans (le_of_eq ?_) (len.trans (mul_le_mul_right ?_ _)) <;> clear len
  · have key (x) (d : ℚ) : ((𝕐).im x d).map ((self 𝕐).act (ϑ (-B))) = (self 𝕐).lat ϑ (self 𝕐).Γ (x * ϑ (d - B)) d :=
      ((self 𝕐).im_mul _ x ((𝕐).Γ d)).symm.trans (by rw [Ambient.lat, mul_assoc, ϑ.mul (c := -B), ϑ.comm])
    have eq (a x e) : a * ev (ϑ (B - T)) * x * ϑ (T - e - B) = a * x * ϑ (-e) := by rw [(ϑ.scalar _).ev_eq, (ϑ.comm _ x).right_comm, mul_assoc, ϑ.mul (c := -e)]
    simp only [idealInDegree, Ambient.null, Submodule.map_sup, Submodule.map_iSup, ← Rat.cast_sub, key, zero_add, ← sub_sub, sub_sub_cancel, eq, sub_sub_cancel_left]
  have key {ι : Type} (D e : ι → ℚ) (f : ι → (𝕊).R) {u} (comm : ∀ f, Commute u f) : (.range fun i => ((((τ - t + D i : ℚ) : ℝ), ((0 + (B - T) + e i : ℚ) : ℝ)), u * f i)) =
      Gens.mul (.range fun i => ((D i, e i), f i)) {(((τ : ℝ), (B : ℝ)) - ((t : ℝ), (T : ℝ)), u)} := by simp [Gens.mul, ← Set.range_comp', (comm _).eq, add_comm]
  refine le_of_eq_of_le (congrArg₂ (fun a b => (𝕊).space₂.excess a (b ∪ gens 𝔣) (τ, B)) (key D e f comm) (key D' e' g comm)) (near_trans small ?_)
  rw [Space₂.ideal_union, Space₂.ideal_union, Gauge.sup_left, Gauge.eq_zero _ le_sup_left, zero_add]; exact ((𝕊).G.anti_right (le_sup_of_le_right le_sup_right)).trans fin

end Extension
end FormsAsCovers.Summit.Robustness.Slow

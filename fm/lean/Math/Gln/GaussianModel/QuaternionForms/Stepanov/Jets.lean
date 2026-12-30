import Gln.GaussianModel.QuaternionForms.Disc.GreenMeasure.Theorems

noncomputable section
namespace QuaternionForms.Stepanov
open GaussianFoundations.Laurent Set Function
open PowerSeries (C)
open scoped ENNReal PowerSeries
set_option linter.unusedSectionVars false

variable {F E D : Type} [VField F] [VComplete F] [VField E] [VComplete E] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D]
  {S : Scaling F D} (Δ : Disc S) {e : Const F →ᵣ 𝒪 E} {x y : Point e} {A B P Q : Profile D} {s s' : ℝ} {r : 𝒪 E} {f : (𝒪 E)⟦X⟧}

theorem exists_mul_C {τ : 𝒪 E} (w : Within s' s (τ : E)) (h : f ∈ deep s) : ∃ g, g * C τ = f :=
  ⟨.mk fun n => .mk ((PowerSeries.coeff n f : 𝒪 E) * Ring.inverse (τ : E)) (le_v_mul_of_le (mem_deep.1 h _) w.inv (by simp)),
    by ext; rw [PowerSeries.coeff_mul_C, PowerSeries.coeff_mk]; exact Ring.inverse_mul_cancel_right _ _ w.unit⟩

theorem C_mem_deep (h : s ≤ v (r : E)) : f * C r ∈ deep s := mem_deep.2 fun m => by
  rw [show C r = MvPowerSeries.C r from rfl, MvPowerSeries.coeff_mul_C]; exact h.trans (v_le_mul_left (𝒪.v_nonneg _) _)

def poly : (Const F)⟦X⟧ := Δ.exists_complements.choose

def part : ℝ → Const F := Δ.exists_complements.choose_spec.choose

theorem lies_poly : Lies (range (Δ.frames 0)) (poly Δ, part Δ) := Δ.exists_complements.choose_spec.choose_spec.1
theorem part_mul : part Δ s * part Δ s = part Δ s := (Δ.exists_complements.choose_spec.choose_spec.2.1 s s).trans (by rw [min_self]; rfl)
theorem rank_part (h : P.mass ≤ 1) : ‖part Δ P.mass‖ = P.mass := (Δ.exists_complements.choose_spec.choose_spec.2.2 _ ⟨P.mass_nonneg, h⟩).1

theorem basis (h : P.mass ≤ 1) (d : x.depth ≠ 0) :
    IsBasisMod C (Δ.ker P x) (fun _ : Unit => e (part Δ P.mass)) fun _ => e.series (poly Δ * C (part Δ P.mass)) :=
  Δ.isBasisMod_ker (Δ.exists_complements.choose_spec.choose_spec.2.2 _ ⟨P.mass_nonneg, h⟩).2 d

theorem free (h : P.mass ≤ 1) (d : x.depth ≠ 0) (m : e.series (poly Δ) * C (e (part Δ P.mass) * r) ∈ Δ.ker P x) : e (part Δ P.mass) * r = 0 :=
  (basis Δ h d).free (fun _ => r) (by simpa [mul_assoc] using m) ()

theorem span (h : P.mass ≤ 1) (d : x.depth ≠ 0) (f) : ∃ r, f - e.series (poly Δ) * C (e (part Δ P.mass) * r) ∈ Δ.ker P x :=
  let ⟨r, m⟩ := (basis Δ h d).span f; ⟨r (), by simpa [mul_assoc] using m⟩

theorem depth_id : (Point.id F).depth ≠ 0 := by simp [Point.depth]

theorem exists_jet (P : Profile D) : ∃ j : 𝒪 F, Lies (range (Δ.frames 0)) j ∧
    (P.mass ≤ 1 → 𝒪.ofConst F (part Δ P.mass) * j = j ∧ (𝒪.ofConst F).series (poly Δ) * C (1 - j) ∈ Δ.K P) := by
  by_cases h : P.mass ≤ 1
  swap; · exact ⟨0, by simp [h]⟩
  obtain ⟨r, m⟩ := span Δ h depth_id ((𝒪.ofConst F).series (poly Δ))
  refine ⟨𝒪.ofConst F (part Δ P.mass) * r, (lies_pair (lies_poly Δ) (Lies.mono (T := range (Δ.frames 0)) (Δ.isKernel P).lies ?_)).of fun g e => ?_,
    fun _ => ⟨by rw [← mul_assoc, ← map_mul, part_mul], by simpa [mul_sub] using m⟩⟩
  · conv_lhs => rw [← Δ.frames_zero_fst]
    exact range_subset_iff.2 fun _ => ⟨_, rfl⟩
  have u : g • poly Δ = poly Δ := congr($e.1.1)
  have p : g • part Δ P.mass = part Δ P.mass := congr($e.1.2 _)
  have k : g • Δ.ker P (.id F) = Δ.ker P (.id F) := by simpa using congr($e.2)
  have := sub_mem m (k ▸ RIdeal.smul_mem_copy.2 m)
  simpa [mul_sub, sub_eq_zero, ← map_smul, p] using free Δ (r := g • r - r) h depth_id (by simpa [smul_sub, mul_sub, ← map_smul, u, p] using this)

def jet (P : Profile D) : 𝒪 F := (exists_jet Δ P).choose

theorem lies_jet (P) : Lies (range (Δ.frames 0)) (jet Δ P) := (exists_jet Δ P).choose_spec.1

section
variable (h : P.mass ≤ 1)
include h

theorem jet_spec : 𝒪.ofConst F (part Δ P.mass) * jet Δ P = jet Δ P ∧ (𝒪.ofConst F).series (poly Δ) * C (1 - jet Δ P) ∈ Δ.K P := (exists_jet Δ P).choose_spec.2 h

theorem part_jet (x : Point e) : e (part Δ P.mass) * x (jet Δ P) = x (jet Δ P) := by simpa using congr(x $((jet_spec Δ h).1))

theorem sub_mem_ker (x : Point e) (r) : e.series (poly Δ) * C r - e.series (poly Δ) * C (x (jet Δ P) * r) ∈ Δ.ker P x := by
  simpa [mul_sub, sub_mul, mul_assoc] using RIdeal.mul_mem (I := Δ.ker P x) (RIdeal.mem_push x.hom.series (jet_spec Δ h).2) (C r)

theorem mem_ker (d : x.depth ≠ 0) : e.series (poly Δ) * C r ∈ Δ.ker P x ↔ x (jet Δ P) * r = 0 := by
  refine ⟨fun m => ?_, fun z => by simpa [z] using sub_mem_ker Δ h x r⟩
  have := (Submodule.sub_mem_iff_right _ m).1 (sub_mem_ker Δ h x r)
  rw [← part_jet Δ h, mul_assoc] at this ⊢
  exact free Δ h d this

theorem jet_part (x : Point e) : x (jet Δ P) * e (part Δ P.mass) = e (part Δ P.mass) := by
  have i : 𝒪.ofConst F (part Δ P.mass) * ((1 - jet Δ P) * 𝒪.ofConst F (part Δ P.mass)) = (1 - jet Δ P) * 𝒪.ofConst F (part Δ P.mass) := by
    rw [← mul_assoc, mul_one_sub, show _ * jet Δ P = jet Δ P from part_jet Δ h (.id F), sub_mul, ← map_mul, part_mul, one_sub_mul]
  have := i ▸ free Δ h depth_id (by rw [i]; simpa [sub_mul, mul_sub] using sub_mem_ker Δ h (.id F) (𝒪.ofConst F (part Δ P.mass)))
  exact (by simpa [sub_mul, sub_eq_zero] using congr(x $this) : e _ = _).symm

theorem jet_idem : jet Δ P * jet Δ P = jet Δ P := by
  have a := part_jet Δ h (.id F); have b := jet_part Δ h (.id F)
  simp only [Point.id_hom, NHom.id_apply] at a b
  nth_rw 2 [← a]; rw [← mul_assoc, b, a]

theorem rank_jet : ‖(jet Δ P : F)‖ = P.mass := by
  rw [← rank_part Δ h]
  exact le_antisymm ((congr(‖($(part_jet Δ h (.id F)) : F)‖)).ge.trans (rank_mul_le_left (R := F) ..))
    ((congr(‖($(jet_part Δ h (.id F)) : F)‖)).ge.trans (rank_mul_le_left (R := F) ..))

theorem jet_mul (l : B ≤ P) : jet Δ B * jet Δ P = jet Δ B := by
  have := (mem_ker Δ ((Profile.mass_mono l).trans h) depth_id).1 (Δ.ker_anti _ l ((mem_ker Δ h depth_id (r := 1 - jet Δ P)).2 (by simp [mul_sub, jet_idem Δ h])))
  exact (by simpa [mul_sub, sub_eq_zero] using this : jet Δ B = _).symm

theorem mem_ker_sup (d : x.depth ≠ 0) : e.series (poly Δ) * C r ∈ Δ.ker P x ⊔ deep s ↔ s ≤ v (x (jet Δ P) * r : E) := by
  refine ⟨fun m => le_v_of_forall_lt fun t l => ?_, fun l => by
    simpa using Submodule.add_mem_sup (sub_mem_ker Δ h x r) (C_mem_deep (f := e.series (poly Δ)) (r := x (jet Δ P) * r) l)⟩
  obtain p | p := le_total t 0
  · exact le_v_of_le (x (jet Δ P) * r).v_nonneg p
  obtain ⟨τ, w⟩ := exists_within E l
  lift τ to 𝒪 E using le_v_of_le w.le p
  obtain ⟨a, i, b, j, k⟩ := Submodule.mem_sup.1 m
  obtain ⟨g, rfl⟩ := exists_mul_C w j
  obtain ⟨q, n⟩ := span Δ h d g
  generalize e _ * q = q at n
  have := (mem_ker Δ h d (r := r - q * τ)).1 (by simpa [mul_sub, sub_mul, mul_assoc, ← k, add_sub_assoc] using add_mem i (RIdeal.mul_mem n (C τ)))
  rw [mul_sub, sub_eq_zero, ← mul_assoc] at this
  rw [← 𝒪.coe_mul, this]; exact w.le.trans (v_le_mul_left (𝒪.v_nonneg _) _)

theorem covering (k : B.mass ≤ 1) (f : B.Fits A P) (z : y (jet Δ P) * r = 0) (l : .ofReal s ≤ Δ.G A x y) : s ≤ v (x (jet Δ B) * r : E) := by
  by_cases! d : x.depth = 0 ∨ y.depth = 0
  · exact le_v_of_le (x (jet Δ B) * r).v_nonneg (by simpa [PreDisc.G, Δ.green_of_depth d] using l)
  · exact (mem_ker_sup Δ k d.1).1 (Δ.covering f l ((mem_ker Δ h d.2).2 z))

theorem exists_diagonal {W K M : Profile D} (w : W.mass ≤ 1) (k : K ≤ W) (m : M ≤ W) {g : 𝔖} (a : Δ.frames 0 ⫫ g • Δ.frames 0) :
    ∃ r : 𝒪 F, (∀ B ≤ W, ∀ A ≤ W, B.Fits A.adj P → jet Δ B * g • jet Δ A * r = 0) ∧
      (K.mass - P.mass) * M.mass ≤ rks 0 ((jet Δ K * g • jet Δ M * r : 𝒪 F) : F) := by
  have a' : Δ.frames 0 ⫫ Δ.perm 1 • Δ.frames 0 := by simpa using Δ.frames_apart zero_ne_one
  wlog e : g = Δ.perm 1 generalizing g
  · obtain ⟨r, x, y⟩ := this a' rfl
    obtain ⟨γ, e, f⟩ := Frame.exists_perm₂ a' a
    rw [← mul_smul] at f
    have e (P) : γ • jet Δ P = jet Δ P := (lies_jet Δ P).fixed (by simpa using Frame.smul_eq_iff.1 e)
    have f (P) : γ • Δ.perm 1 • jet Δ P = g • jet Δ P := (mul_smul ..).symm.trans ((lies_jet Δ P).congr (by simpa using Frame.smul_eq_iff.1 f))
    exact ⟨γ • r, fun B b A a i => by simpa [e, f] using congr(γ • $(x B b A a i)), by rwa [← e, ← f, ← smul_mul', ← smul_mul', 𝒪.coe_smul, rks_smul]⟩
  let c := 𝒪.ofConst F
  let U := Series.inVar (0 : Fin 2) (c.series (poly Δ)) * Series.inVar 1 (c.series (g • poly Δ))
  let I (B A) := Δ.𝒦 (0 : Fin 2) B (.pt (.id F)) ⊔ Δ.𝒦 1 A (.pt (.id F))
  have ms {B} (b : B ≤ W) := (Profile.mass_mono b).trans w
  obtain ⟨lu, lp⟩ := lies_prod.1 (lies_poly Δ)
  have ap {α β : Type} [MulAction 𝔖 α] [MulAction 𝔖 β] {x : α} {y : β} (l : Lies (range (Δ.frames 0)) x) (k : Lies (range (Δ.frames 0)) y) : x ⫫ g • y :=
    (l.of_frame (by simpa using ((k.of_frame (by simpa using a.smul g⁻¹ : g⁻¹ • Δ.frames 0 ⫫ _)).smul g).symm)).symm
  have tower {B A : Profile D} (b : B.mass ≤ 1) (a : A.mass ≤ 1) (y : Arg 2 c) (o : y.IsSubstitutable₂ 0) :
      IsBasisMod MvPowerSeries.C (Δ.𝒦 0 B y ⊔ Δ.𝒦 1 A (.pt (.id F))) (fun _ : Unit × Unit => c (part Δ B.mass * g • part Δ A.mass))
        fun _ => U * .C (c (part Δ B.mass * g • part Δ A.mass)) := by
    have lb := lp.apply B.mass; have la := lp.apply A.mass
    convert! (Δ.isKernel B).tower (Δ.isKernel A) zero_ne_one o depth_id ((lies_poly Δ).of (by simp +contextual [funext_iff]))
      (Δ.ker_id ▸ basis Δ b depth_id) (Δ.ker_id ▸ basis Δ a depth_id) using 2
    · simp [e]
    have := ap lb lu
    simpa [U, ← e, ← map_smul] using (Series.inVar_apart (i := (1 : Fin 2)) (c.series.apart (Series.C_apart (c.apart this)).symm)).comm.mul_mul_mul_comm ..
  have zero {B A} (b : B ≤ W) (a : A ≤ W) {r} (m : U * .C r ∈ I B A) : jet Δ B * g • jet Δ A * r = 0 := by
    have x := RIdeal.mem_push (Series.inVar (0 : Fin 2)) (jet_spec Δ (ms b)).2
    have y := RIdeal.mem_push (Series.inVar (1 : Fin 2)) (RIdeal.smul_mem_copy (g := g).2 (jet_spec Δ (ms a)).2)
    rw [smul_mul', ← map_smul, Series.copy_C₁] at y
    rw [map_mul, Series.inVar_C] at x y
    have p := ap (lies_jet Δ B) lu; have q := ap lu lu; have o := ap lu (lies_jet Δ A); have n := ap (lies_jet Δ B) (lp.apply A.mass)
    have x : U * .C (1 - jet Δ B) ∈ I B A := Submodule.mem_sup_left <| by
      rw [Δ.𝒦_pt, Fin.val_zero, Δ.perm_zero, one_smul, Δ.ker_id, (Series.inVar_apart (c.series.apart (Series.C_apart (by apart)).symm)).comm.right_comm]
      exact RIdeal.mul_mem x _
    have y : U * .C (1 - g • jet Δ A) ∈ I B A := Submodule.mem_sup_right <| by
      rw [Δ.𝒦_pt, Fin.val_one, ← e, Δ.ker_id, mul_assoc, (Series.inVar_apart (c.series.apart (by apart))).comm.eq]
      exact RIdeal.mul_mem (by simpa [smul_sub] using y) _
    have i : c (part Δ B.mass * g • part Δ A.mass) * (jet Δ B * g • jet Δ A * r) = jet Δ B * g • jet Δ A * r := by
      rw [← mul_assoc, map_mul, (Apart.comm (by apart)).mul_mul_mul_comm, map_smul, ← smul_mul']
      exact congr($(part_jet Δ (ms b) (.id F)) * g • $(part_jet Δ (ms a) (.id F)) * r)
    refine i.symm.trans ((tower (ms b) (ms a) (.pt (.id F)) depth_id).free (fun _ => _) ?_ ((), ()))
    rw [Fintype.sum_subsingleton _ ((), ()), mul_assoc U, ← map_mul, i]
    convert sub_mem (sub_mem m (RIdeal.mul_mem y (.C r))) (RIdeal.mul_mem x (.C (g • jet Δ A * r))) using 1
    simp only [map_mul, map_sub, map_one]; noncomm_ring
  obtain ⟨ρ, i⟩ := (tower h (ms m) (.var 1) one_ne_zero).span U
  obtain ⟨δ, i, f, j, s⟩ := Submodule.mem_sup.1 i
  obtain ⟨r, n⟩ := (tower w w (.pt (.id F)) depth_id).span δ
  rw [Fintype.sum_subsingleton _ ((), ()), mul_assoc U, ← map_mul] at n s
  generalize c _ * r _ = r at n
  have n {B A} (b : B ≤ W) (a : A ≤ W) : δ - U * .C r ∈ I B A := sup_le_sup (Δ.𝒦_anti _ b) (Δ.𝒦_anti _ a) n
  refine ⟨r, fun B b A a f => zero b a ((Submodule.sub_mem_iff_right _ (by simpa using Δ.binomial_mid (y := .pt (.id F)) f zero_ne_one (by simp) (by simp) i)).1 (n b a)), ?_⟩
  have z := zero k m (r := 1 - c (part Δ P.mass * g • part Δ M.mass) * ρ ((), ()) - r) <| by
    convert add_mem (n k m) (Submodule.mem_sup_right j) using 1
    rw [map_sub, map_sub, map_one, mul_sub, mul_one_sub, ← s]; abel
  rw [mul_sub, sub_eq_zero, mul_one_sub, sub_eq_iff_eq_add] at z
  have p := ap (lies_jet Δ K) (lies_jet Δ M)
  have x := (congrArg (fun a : 𝒪 F => rks 0 (a : F)) z).trans_le (rks_add_le (E := F) ..)
  beta_reduce at x
  have y : ‖((jet Δ K * g • jet Δ M : 𝒪 F) : F)‖ = K.mass * M.mass := by
    rw [𝒪.coe_mul, Apart.rank_mul (by apart)]; simp [rank_jet, ms k, ms m]
  rw [rks_idem (e := ((jet Δ K * g • jet Δ M : 𝒪 F) : F))
    (congrArg 𝒪.val (IsIdempotentElem.mul_of_commute p.comm (jet_idem Δ (ms k)) (by rw [IsIdempotentElem, ← smul_mul', jet_idem Δ (ms m)]))) le_rfl, y] at x
  have := (rks_le_rank 0 _).trans ((rank_mul_le_right ((jet Δ K * g • jet Δ M : 𝒪 F) : F) _).trans
    (rank_mul_le_left ((part Δ P.mass * g • part Δ M.mass : Const F) : F) (ρ ((), ()))))
  rw [Const.rank_coe, (ap (lp.apply _) (lp.apply _)).rank_mul, rank_smul, rank_part Δ h, rank_part Δ (ms m)] at this
  rw [sub_mul, sub_le_iff_le_add]; exact x.trans (add_le_add le_rfl this)
end

end QuaternionForms.Stepanov

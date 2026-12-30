import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.KernelFormula.DirectImageRing
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.KernelFormula.HomogeneousBounds
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.KernelFormula.Hypotheses
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Different.Towers

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks.Formula
open GaussianFoundations GaussianFoundations.Laurent Filter Topology Grand FormsAsCovers.Blur.True Diagonal
open Grand.Variety (late od)
open Steady (jump fastSubsequence jump_mk)
open Layer (deg)
open scoped ENNReal FormsAsCovers.Blur.True
set_option maxHeartbeats 800000

section
variable {K : Type} [OpField K] {d : ℕ} [NeZero d] (X : Polarised K Unit d)

theorem exists_bound (x : ℝ) : ∃ k : ℚ, x ≤ k ∧ 1 ≤ k := (exists_rat_gt (max x 1)).imp fun _ lt => ⟨le_of_max_le_left lt.le, by exact_mod_cast (le_max_right x 1).trans lt.le⟩

theorem sized {𝔾 : Type} [Group 𝔾] [MulSemiringAction 𝔾 X.Lim] {C : ℝ} {C' : ℚ} (sym : X.geometry.Symmetric 𝔾) (strong : X.geometry.Strong 𝔾) (hom : X.geometry.Uniform 𝔾 C)
    (le : C ≤ C') (one : 1 ≤ C') : Sized 𝔾 X.geometry C' X.tower.v d :=
  ⟨⟨sym, strong, fun _ _ _ p l => hom p (l.trans' (by gcongr)), X.ample, X.loose, by positivity, fun l => X.tower.Γ_eq_bot fun p => (p ()).not_ge l⟩, one, X.tower.v_pos,
    fun p => by simpa using X.len_Γ p⟩

theorem isJumps : IsJumps X.geometry (Steady.fast.map fun j => jump j) where
  mul := Steady.jump_mul
  mem := by rintro _ x ⟨w, rfl⟩; exact Steady.jump_mem (a := fun _ => w) X.tower
  le {ι _ x y _ t' r} := by
    rintro ⟨t, rfl⟩ rat le
    choose s e using rat
    obtain rfl := funext e
    induction r with
    | top => exact .of_forall fun _ => le_top
    | coe r =>
      refine (Steady.Rk_jump X.tower (x := fun _ : Unit => x) (x' := y) (t := fun _ _ => t) (t' := fun i _ => s i) r.coe_nonneg fun ε p => .of_forall fun m => ?_).mono fun j l => ?_
      · rw [Tower.image, ciSup_const]; exact (le m).trans (ENNReal.ofReal_coe_nnreal.ge.trans (ENNReal.ofReal_le_ofReal (by linarith)))
      · rwa [Tower.image, ciSup_const, ENNReal.ofReal_coe_nnreal] at l
  sub x y := by
    obtain ⟨x, rfl⟩ := UltraPower.mk_surjective late x; obtain ⟨y, rfl⟩ := UltraPower.mk_surjective late y
    refine ((jump_mk fun _ => x).and ((jump_mk fun _ => y).and (jump_mk fun _ => x - y))).mono fun j ⟨a, b, c⟩ => ?_
    change jump j _ = jump j _ - jump j _
    rw [a, b, ← map_sub, ← map_sub, c]; rfl
  one := by simpa using Steady.fastSubsequence_diag (1 : X.F)

theorem fastSubsequence_map {F F' : Type} [OpField F] [OpField F'] (φ : F →ₒ F') (x) : ∀ᶠ j in Steady.fast, fastSubsequence j (UltraPower.map late φ x) = UltraPower.map late φ (fastSubsequence j x) := by
  obtain ⟨x, rfl⟩ := UltraPower.mk_surjective late x
  filter_upwards [jump_mk fun _ => x, jump_mk fun _ => (φ <| x ·)] with j a b
  simp only [fastSubsequence, a, UltraPower.map_mk, b]

theorem exists_between {R : Type} [Ring R] {𝓢 𝓢' : Graded (ℚ × ℚ) R} {ψ : R ≃+* R} {𝔞} (sub : 𝔞 ⊆ 𝓢.all) (new : Prod.map id ψ '' 𝔞 ⊆ 𝓢'.all) :
    ∃ 𝓣 ≤ 𝓢', (∀ {D f}, f ∈ 𝓣.sec D → ψ.symm f ∈ 𝓢.sec D) ∧ ∀ p ∈ 𝔞, ψ p.2 ∈ 𝓣.sec p.1 :=
  ⟨_, Graded.closure_le.2 new, Graded.mem_of_le (𝓡' := 𝓢.comap (.id _) ψ.symm.toRingHom) (Graded.closure_le.2 (Set.image_subset_iff.2 fun p m =>
    show ψ.symm (ψ p.2) ∈ 𝓢.sec p.1 by rw [ψ.symm_apply_apply]; exact sub m)), fun _ m => Graded.subset_closure (Set.mem_image_of_mem _ m)⟩

theorem od_mem_consts {c : X.Lim} (m : c ∈ QuaternionForms.consts X.Lim) : od c ∈ QuaternionForms.consts X.Lim := by
  obtain ⟨u, e⟩ := exists_exchange TestsBoundedBy.odd (Set.countable_singleton c)
  convert mul_mem (mul_mem u.1.2 m) u⁻¹.1.2
  rw [e c rfl, mul_assoc, ← Subring.coe_mul, u.mul_inv]; exact (mul_one _).symm

end

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Setting L n} {𝔾 : Subgroup (GL (Fin n) 𝔸)} {V : Submodule ℚ (Grand.Test (Fin n) ℝ)}
  {stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V} {A : Set (Op (Sht (matrices L) n))} {M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A} [NeZero (2 * frank n - 2)]
  {Q : HodgeSquare M} {γ : ℕ → V} {mem : ∀ i, (γ i).1 ∈ thetas n} {𝔎 ℒ H : Type} [Group 𝔎] [Group H] [Preorder ℒ] [OrderBot ℒ] {𝓒 : Cells n 𝔎 ℒ} {ι : H →* 𝔾}
  {ν C : ℝ} {k t τ C' : ℚ} {𝓢 𝓢' : Graded (ℚ × ℚ) (Q.square mem).R} {Φ Φ' : ℚ × ℚ → ℚ × ℚ → (Q.square mem).R → M.X.Lim} {U U' : Set (Label n)}

local notation "𝕊" => Q.square mem

variable (M) in
theorem fastSubsequence_theta (settles : NearlyContainsFixedTheta γ) (pos : 0 < k) : ∀ᶠ j in Steady.fast, ∃ u ∈ sec M.X.Lim 0, fastSubsequence j (HodgeSquare.theta M γ k) = HodgeSquare.theta M γ k * u := by
  have scalar (t) : IsScalar (HodgeSquare.theta M γ t) := isScalar_mk (.of_forall fun _ => M.scalar _)
  have key (i : ℕ) : ∃ v ∈ sec M.X.Lim (1 / (i + 1) : ℚ), IsUnit v ∧ ∀ᶠ j in Steady.fast,
      HodgeSquare.theta M γ (-k) * fastSubsequence j (HodgeSquare.theta M γ k) * v ∈ sec M.X.Lim (1 / (i + 1) : ℚ) := by
    obtain ⟨η, p, e⟩ : ∃ η > 0, (1 / (i + 1) : ℚ) = k * η := ⟨1 / (i + 1) / k, by positivity, by field_simp⟩
    obtain ⟨u, -, rest⟩ := settles η p
    have m : HodgeSquare.theta M γ k * UltraPower.diag late (M.x (k • (η - 1) • u)) ∈ sec M.X.Lim (k * η : ℚ) := Set.mem_of_eq_of_mem (map_mul (UltraPower.mk late) ..).symm <|
      M.X.tower.scalar_mem (a := real fun _ => k * η) <| rest.mono fun i ⟨r, m, e⟩ => by
        rw [approx_rat, M.scalars (mul_pos pos p).le]
        have : approx (fun _ : Unit => (k : ℝ)) i = fun _ => k := approx_rat (fun _ => k) i
        exact ⟨_, ⟨r, m, rfl⟩, by simp only [mul_smul, e, smul_add, M.x.map_add_eq_mul, Pi.mul_apply, this]; rfl⟩
    refine e ▸ ⟨_, m, (scalar k).1.mul ((M.scalar _).1.map _), ?_⟩
    filter_upwards [Steady.jump_mem (a := fun _ => k * η) M.X.tower fun _ => m, Steady.fastSubsequence_diag (M.x (k • (η - 1) • u)),
      Steady.jump_mul (fun _ => HodgeSquare.theta M γ k) fun _ => UltraPower.diag late (M.x (k • (η - 1) • u))] with j a b c
    rw [c, ← fastSubsequence, ← fastSubsequence, b] at a
    rwa [mul_assoc, ← ((scalar k).commute _).left_comm, ← mul_assoc, ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one, one_mul]
  choose v m unit key using key
  refine (eventually_countable_forall.2 key).mono fun j key => ⟨HodgeSquare.theta M γ (-k) * fastSubsequence j (HodgeSquare.theta M γ k), ?_, by
    rw [← mul_assoc, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one, one_mul]⟩
  generalize HodgeSquare.theta M γ (-k) * fastSubsequence j (HodgeSquare.theta M γ k) = u at key
  push_cast at m key
  obtain ⟨_, a, b⟩ := ((M.X.geometry.lim_const u).and <| M.X.loose.lim_mem (x := fun _ => u) (a := 0) fun t p ε q =>
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (M.X.geometry.narrow (fun _ => M.X.len_Γ) p q)).mono fun i l =>
      ((M.X.geometry.G.map_le (M.X.geometry.act u) ..).trans (l _ (m i) (by rw [isUnit_iff_rank.1 (unit i)]; exact sub_le_self _ (by positivity)))).trans' <|
        M.X.geometry.G.anti_right ((M.X.geometry.times_mul ..).ge.trans (M.X.geometry.times_le.2 fun _ x => sec_smul (key i) x))).exists
  exact a ▸ b

theorem fastSubsequence_power (settles : NearlyContainsFixedTheta γ) (pos : 0 < k) : ∀ᶠ j in Steady.fast, ∃ u ∈ (𝕊).sec 0, fastSubsequence j ((𝕊).theta (k, k)) = (𝕊).theta (k, k) * u := by
  filter_upwards [fastSubsequence_theta M settles pos, fastSubsequence_map Q.y (HodgeSquare.theta M γ k), fastSubsequence_map Q.x (HodgeSquare.theta M γ k),
    Steady.jump_mul (fun _ => (𝕊).fst ((𝕊).Θ k)) fun _ => (𝕊).snd ((𝕊).Θ k)] with j ⟨u, m, e⟩ a b c
  rw [e, map_mul] at a b
  have m := Q.mem_sec₁ mem m
  refine ⟨_, by simpa using! (𝕊).mul_mem m.1 m.2, c.trans ((congrArg₂ (· * ·) a b).trans (Commute.mul_mul_mul_comm ?_ ..))⟩
  exact (((isScalar_mk (.of_forall fun _ => M.scalar _)).map (UltraPower.map late Q.x)).commute _).symm

theorem IsLabelled.sized (h : IsLabelled Q mem 𝓒 ι C) (le : C ≤ C') (one : 1 ≤ C') : letI := sequences M ι; Sized (ℕ → H) M.X.geometry C' M.X.tower.v (2 * frank n - 2) :=
  letI := sequences M ι
  have ⟨sym, strong⟩ := M.X.symmetric 𝔾
  Formula.sized M.X ⟨fun _ => sym.const _, fun _ => sym.sec _, fun _ => sym.len _⟩ ⟨strong.kernel, fun _ => strong.len _⟩ h.hom le one

variable (h : IsDirect Q mem true ν τ 𝓢 Φ)
include h

theorem toPush : Push Φ M.X.geometry (.ofReal (ν / M.X.tower.v)) τ 𝓢 := ⟨h.isRep, h.le, h.mem_sec, h.shift, h.len, Layer.spans_rels, isPure Q mem⟩

theorem exists_extension {𝔞} (sub : 𝔞 ⊆ (𝕊).graded.all) (count : 𝔞.Countable) :
    ∃ 𝓢' Φ', IsDirect Q mem true ν τ 𝓢' Φ' ∧ 𝓢.all ⊆ 𝓢'.all ∧ 𝔞 ⊆ 𝓢'.all ∧ ∀ t, ∀ p ∈ 𝓢.all, mat Φ' t p = mat Φ t p := by
  obtain ⟨Φ', k, e⟩ := h.extend sub count
  exact ⟨_, Φ', k, fun _ m => Graded.subset_closure (.inl (.inl m)), fun _ m => Graded.subset_closure (.inl (.inr m)), fun t p m => e _ _ _ (by simpa using! m)⟩

variable {G : Type} [Group G] [MulSemiringAction G M.X.Lim] {C₁ : ℝ} (nice : Nice G M.X.geometry C₁) [Countable ℒ]
include nice

theorem takes_conj (h' : IsDirect Q mem true ν τ 𝓢' Φ') (sub : 𝓢.all ⊆ 𝓢'.all) (same : ∀ t, ∀ p ∈ 𝓢.all, mat Φ' t p = mat Φ t p) (le : t ≤ τ) {𝔞} {κ : ℚ → (QuaternionForms.consts M.X.Lim)ˣ} {φ : M.X.Lim → M.X.Lim}
    {ψ : (𝕊).R → (𝕊).R} (conj : Conjugates 𝔞 (κ <| first true ·) (fun a b f => φ (Φ a b f)) fun a b f => Φ' a b (ψ f)) (m : ∀ p ∈ 𝔞, p ∈ 𝓢.all ∧ (p.1, ψ p.2) ∈ 𝓢'.all)
    (one : (0, 1) ∈ 𝔞) (e : ψ 1 = 1) (e' : φ (1 - mat Φ t (0, 1)) = 1 - φ (mat Φ t (0, 1))) : ∃ u : (QuaternionForms.consts M.X.Lim)ˣ,
      (∀ p ∈ 𝔞, ∃ b ∈ sec M.X.Lim 0, u.1.1 * φ (mat Φ t p) = mat Φ' t (p.1, ψ p.2) * b) ∧ ∀ {U U'}, basis 𝕊 U ⊆ 𝔞 → basis 𝕊 U' ⊆ 𝓢.all →
        (∀ p ∈ basis 𝕊 U, (𝕊).Nearly U' 1 0 (ψ p.2)) → Takes M.X.geometry.toSpace 0 u.1.1 ((fun p => (p.1, φ p.2)) '' rel Φ t U) (rel Φ t U') := by
  have key (p) (k : p ∈ 𝔞) : od (κ t).1.1 * φ (mat Φ t p) = mat Φ' t (p.1, ψ p.2) * od (κ (t - p.1.1)).1.1 := conj (a := (t - p.1.1, 0)) (b := (t, p.1.2)) (by simpa)
  have const (t) := const_mem (od_mem_consts M.X (κ t).1.2)
  refine ⟨(κ t).map ((od : M.X.Lim →+* M.X.Lim).restrict _ (QuaternionForms.consts _) fun _ => od_mem_consts M.X).toMonoidHom, fun p k => ⟨_, const _, key p k⟩, fun {U U'} a b near => ?_⟩
  have : rel Φ t U' = rel Φ' t U' := by rw [rel, rel, modulo, modulo, same t _ 𝓢.one_mem]; exact congrArg _ (Set.image_congr fun p k => by rw [same t p (b k)])
  rw [this]
  refine .of_gens (const t) (Set.forall_mem_image.2 (Set.forall_mem_insert.2 ⟨?_, Set.forall_mem_image.2 fun p k => ?_⟩))
  · refine Set.mem_of_eq_of_mem ?_ (ideal_sections_mul (((toPush h').isGens (t := t) (b.trans sub)).secs (.inl rfl)) (const t) rfl)
    change od (κ t).1.1 * φ _ = _
    rw [e', mul_sub, key _ one]; simp [e, sub_mul]
  exact Set.mem_of_eq_of_mem (key p (a k)) (ideal_sections_mul ((toPush h').eqn_mem (p := (p.1, ψ p.2)) nice (b.trans sub) le ⟨(m p (a k)).2, near p k⟩) (const _) (add_comm ..))

theorem tight (holds : Holds 𝓒 𝓢 k) (settles : NearlyContainsFixedTheta γ) (pos : 0 < k) (le : t ≤ τ) : ∀ᶠ j in Steady.fast, ∃ κ : (QuaternionForms.consts M.X.Lim)ˣ,
    (∀ l Z, Takes M.X.geometry.toSpace 0 κ.1.1 (subsequenceGens (jump j) (rel Φ t (part 𝓒 l Z))) (rel Φ t (part 𝓒 l Z))) ∧
      ∃ b ∈ sec M.X.Lim 0, κ.1.1 * fastSubsequence j (mat Φ t (power 𝕊 k)) = mat Φ t (power 𝕊 k) * b := by
  let 𝔞 := insert (0, 1) (insert (power 𝕊 k) (⋃ l, ⋃ Z, basis 𝕊 (part 𝓒 l Z)))
  have sub : 𝔞 ⊆ 𝓢.all := Set.insert_subset 𝓢.one_mem (Set.insert_subset holds.power (Set.iUnion₂_subset holds.part))
  have count : 𝔞.Countable := ((Set.countable_iUnion fun _ => Set.countable_iUnion fun _ => basis_countable).insert _).insert _
  filter_upwards [h.fastSubsequence sub count, (eventually_countable_ball count).2 fun p m => Layer.fastSubsequence_mem (D := p.1) (Graded.mem_of_le h.le (sub m)),
    fastSubsequence_power (Q := Q) (mem := mem) settles pos, Steady.fastSubsequence_diag (1 : (𝕊).F), eventually_map.1 (((isJumps M.X).sub 1 (mat Φ t (0, 1))).and (isJumps M.X).one),
    eventually_countable_forall.2 fun l => eventually_all.2 fun Z => (eventually_countable_ball (basis_countable (S := 𝕊) (U := part 𝓒 l Z))).2 fun p m =>
      Steady.nearly_fastSubsequence _ (basis_subset m).2] with j conj secs ⟨u, mu, eq⟩ one e near
  obtain ⟨𝓢', Φ', h', old, new, same⟩ := exists_extension h (𝔞 := insert (0, u) (Prod.map id (fastSubsequence j) '' 𝔞))
    (Set.insert_subset (by simpa [Graded.all, Square.graded] using! mu) (Set.image_subset_iff.2 secs)) ((count.image _).insert _)
  obtain ⟨κ, conj⟩ := conj _ _ h' ((Set.subset_insert ..).trans new)
  obtain ⟨κ, each, takes⟩ := takes_conj h nice h' old same le conj (fun p m => ⟨sub m, new (.inr ⟨p, m, rfl⟩)⟩) (.inl rfl) (by simpa using one) (e.1.trans (by rw [e.2]))
  obtain ⟨b, mb, e⟩ := each _ (.inr (.inl rfl))
  refine ⟨κ, fun l Z => takes (fun p m => .inr (.inr (Set.mem_iUnion₂.2 ⟨l, Z, m⟩))) (holds.part l Z) (near l Z), _,
    sec_mul ((toPush h').mat_mem (t := t - k) (new (.inl rfl))) mb (by simp), ?_⟩
  rw [e, ← same t _ holds.power, ← mul_assoc, (toPush h').mat_mul (old holds.power) (new (.inl rfl)) (sub_add_cancel ..), add_zero, eq]

theorem like (g : 𝔾 × 𝔾) {ψ : (𝕊).R ≃+* (𝕊).R} (keeps : ∀ {D f}, f ∈ (𝕊).sec D → ψ f ∈ (𝕊).sec D) (e : ∀ f : (𝕊).R, termwise (fun _ => Q.hom g) f = ψ f) {x : G}
    (ex : ∀ s : M.X.Lim, termwise (fun _ => M.acts.hom g.2) s = x • s) (le : t ≤ τ) (a : basis 𝕊 U ⊆ 𝓢.all) (b : basis 𝕊 U' ⊆ 𝓢.all) (eq : ((𝕊).rels U).map ψ = (𝕊).rels U') :
    ∃ κ : (QuaternionForms.consts M.X.Lim)ˣ, Takes M.X.geometry.toSpace 0 κ.1.1 (mv x (rel Φ t U)) (rel Φ t U') := by
  obtain ⟨𝔞, one, all, sub, count⟩ : ∃ 𝔞 : Set ((ℚ × ℚ) × (𝕊).R), (0, 1) ∈ 𝔞 ∧ basis 𝕊 U ⊆ 𝔞 ∧ 𝔞 ⊆ 𝓢.all ∧ 𝔞.Countable :=
    ⟨_, Set.mem_insert .., Set.subset_insert .., Set.insert_subset 𝓢.one_mem a, basis_countable.insert _⟩
  obtain ⟨𝓢', Φ', h', old, new, same⟩ := exists_extension h (𝔞 := Prod.map id ψ '' 𝔞)
    (Set.image_subset_iff.2 fun p m => keeps (Graded.mem_of_le h.le (sub m))) (count.image _)
  obtain ⟨𝓣, small, back, big⟩ := exists_between sub new
  replace small := h'.mono small
  have moved : IsDirect Q mem true ν τ 𝓣 fun a b f => x • Φ a b (ψ.symm f) :=
    h.map (fun _ => g) small.le fun _ _ f m => ⟨ψ.symm f, back m, (e _).trans (ψ.apply_symm_apply f), ex _⟩
  obtain ⟨κ, conj⟩ := moved.unique small
  obtain ⟨κ, -, takes⟩ := takes_conj h nice h' old same le (𝔞 := 𝔞) (κ := κ) (φ := (x • ·)) (ψ := ψ)
    (fun a b f m => by simpa only [ψ.symm_apply_apply] using conj (a := a) (b := b) (s := ψ f) (big _ m))
    (fun p m => ⟨sub m, new ⟨p, m, rfl⟩⟩) one (map_one ψ) (by rw [smul_sub, smul_one])
  exact ⟨κ, takes all b fun p m => (eq.subset (Set.mem_image_of_mem _ (gens_basis ⟨p, m, rfl⟩))).2⟩

theorem moves_single [IsDirectedOrder ℒ] (a : 𝓒.Action 𝕊 H) (e : ∀ g (f : (𝕊).R), termwise (fun _ => Q.hom (ι g.1, ι g.2)) f = a.act g f) (holds : Holds 𝓒 𝓢 k) (le : t ≤ τ)
    (W : Labelled 𝓒 Φ M.X.geometry t) {g : H} {x : G} (ex : ∀ s : M.X.Lim, termwise (fun _ => M.acts.hom (ι g)) s = x • s) : W.Moves x := W.moves_of_like nice fun l => by
  obtain ⟨l', deep, l'', -, index, conj⟩ := ((eventually_ge_atTop l).and (𝓒.conj (a.incl g)⁻¹ ⊥)).exists
  refine ⟨l', deep, l'', finCongr index.symm, fun i => ?_⟩
  generalize finCongr index.symm i = j
  obtain ⟨⟨y, eq⟩, len⟩ := exists_translation a conj i j
  obtain ⟨κ, takes⟩ := like h nice (ι y, ι g) (ψ := a.act (y, g)) (a.mem _) (e (y, g)) ex le (holds.coset i) (holds.coset j) eq
  refine ⟨κ, takes, ?_⟩
  rintro _ ⟨T, rfl⟩
  rw [nice.coker_smul _ ((toPush h).isGens (holds.coset i)), eq_ratCast, (toPush h).coker (holds.coset i) le, (toPush h).coker (holds.coset j) le, len]

omit nice in
theorem IsLabelled.moves [IsDirectedOrder ℒ] (good : IsLabelled Q mem 𝓒 ι C) (holds : Holds 𝓒 𝓢 k) (pos : 0 < k) (le : t + k ≤ τ) {W : Labelled 𝓒 Φ M.X.geometry t}
    (glued : Glued k W) (g : ℕ → H) : letI := sequences M ι; W.Moves g := by
  obtain ⟨C', lC, one⟩ := exists_bound C
  have geom := good.sized lC one
  have acts (g : ℕ → H) (s : M.X.Lim) : letI := sequences M ι; termwise (fun m => M.acts.hom (ι (g m))) s = g • s := rfl
  generalize sequences M ι = action at geom acts ⊢
  obtain ⟨_, small⟩ := good.small
  obtain ⟨a, e⟩ : ∃ a : 𝓒.Action 𝕊 H, ∀ g (f : (𝕊).R), termwise (fun _ => Q.hom (ι g.1, ι g.2)) f = a.act g f := good.dense.elim fun incl k =>
    ⟨Q.cellAction mem ι incl k.1 k.2, fun g f => (termwise_const (Q.hom (ι g.1, ι g.2)) f).trans (Q.translate_eq ι g f).symm⟩
  refine glued.moves (toPush h) holds geom.toNice small le (isJumps M.X) (γ := fun m _ => g m) (fun f => eventually_map.2 ?_)
    (fun m => moves_single h geom.toNice a e holds (by linarith) W (acts fun _ => g m)) fun _ le => eventually_map.2 (tight h geom.toNice holds good.settles pos le)
  simpa only [← acts, termwise_const] using Steady.jump_map (fun m => M.acts.hom (ι (g m))) fun _ => f

end FormsAsCovers.Blur.ModuleRanks.Formula

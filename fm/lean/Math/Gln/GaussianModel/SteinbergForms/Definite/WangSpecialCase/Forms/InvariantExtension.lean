import Gln.GaussianModel.SteinbergForms.Definite.WangSpecialCase.Forms.Averaging
noncomputable section
namespace SteinbergForms.Definite.Wang.Signs
open GaussianFoundations.Ideles Filter Topology MeasureTheory Crossing Forms Function
variable [Datum] {U : Wide} {e : LeafGroup → ℝ} {V : Subgroup (Full D)ˣ} {h k : (Full D)ˣ} {f : NormOneGroup D FullAdeleRing → ℂ} {x y : NormOneGroup D FullAdeleRing}

def powers : Subgroup (Full D)ˣ where
  carrier := {h | ∀ v ∈ primesOverEll, ∃ b, b ^ n = Away.fin v (Finset.notMem_empty v) (unitReducedNorm h).1}
  one_mem' _ _ := ⟨1, by simp⟩
  mul_mem' a b v m := let ⟨x, a⟩ := a v m; let ⟨y, b⟩ := b v m; ⟨x * y, by rw [map_mul, Units.val_mul, map_mul, mul_pow, a, b]⟩
  inv_mem' a v m := let ⟨x, a⟩ := a v m; ⟨x⁻¹, by rw [map_inv, map_units_inv, inv_pow, a]⟩

theorem exists_turn (m : h ∈ Tilde D FullAdeleRing) (x) : ∃ δ, Alg.unitOf FullAdeleRing δ * (turn h x).1 = x.1 * h :=
  Classical.epsilon_spec (p := fun y : NormOneGroup D FullAdeleRing => ∃ δ, Alg.unitOf FullAdeleRing δ * y.1 = x.1 * h) (exists_comm.1 (mem_Gt.1 (mul_mem (G_le_Gt x.2) m)))

theorem apply_turn (p : IsPeriodic f) (δ) (eq : Alg.unitOf FullAdeleRing δ * y.1 = x.1 * h) : f (turn h x) = f y := by
  obtain ⟨γ, o : _ * (turn h x).1 = _⟩ := Classical.epsilon_spec (p := fun y : NormOneGroup D FullAdeleRing => ∃ δ, Alg.unitOf FullAdeleRing δ * y.1 = x.1 * h) ⟨y, δ, eq⟩
  have e : Alg.unitOf FullAdeleRing (γ⁻¹ * δ) * y.1 = (turn h x).1 := by rw [map_mul, mul_assoc, eq, ← o]; simp
  exact (congrArg f (Subtype.ext e.symm)).trans (p.2 ⟨_, (unitAddr_mem_G (R := FullAdeleRing)).1 ((mul_mem_cancel_right y.2).1 (e ▸ (turn h x).2))⟩ y)

theorem isPeriodic_turn (p : IsPeriodic f) (m : h ∈ Tilde D FullAdeleRing) : IsPeriodic fun x => f (turn h x) := by
  refine ⟨?_, fun γ x => let ⟨δ, e⟩ := exists_turn m x; apply_turn p (γ * δ) (by simp [mul_assoc, e])⟩
  obtain ⟨δ, g, rfl⟩ := mem_Gt.1 m
  exact (p.1.comp (show Continuous (G.conj (Alg.unitOf FullAdeleRing δ)⁻¹ · * g) by fun_prop)).congr fun x => (apply_turn p δ (by simp [mul_assoc])).symm

theorem conv_turn (t : IsTest U e) (p : IsPeriodic f) (u : h ∈ U.group) (m : h ∈ Tilde D FullAdeleRing) (x) : conv e f (turn h x) = conv e (fun x => f (turn h x)) x := by
  obtain ⟨δ, eq⟩ := exists_turn m x
  have a (g : NormOneGroup D FullAdeleRing) : f (turn (x.1 * h * g) 1) = f (turn h x * g) := apply_turn p δ (by simp [← mul_assoc, eq])
  have b (g : NormOneGroup D FullAdeleRing) : turn (x.1 * g * h) 1 = turn h (x * g) := by simp only [turn, Subgroup.coe_one, one_mul, Subgroup.coe_mul]
  simpa only [act, conv, a, b] using t.act_mul u (fun g => f (turn g 1)) x

theorem unitOf_central (b : Fˣ) : Alg.unitOf FullAdeleRing (b.map (algebraMap F D).toMonoidHom) = central (b.map (algebraMap F FullAdeleRing).toMonoidHom) := Units.ext (Alg.of_algebraMap _)

def idle : Subgroup (Full D)ˣ := ((unitReducedNorm (B := D)).comp (central.comp (Units.map (algebraMap F FullAdeleRing).toMonoidHom))).range.comap unitReducedNorm

instance : idle.Normal := Subgroup.normal_comap _

theorem relIndex_fixingSubgroup_ne_zero : idle.relIndex (steady 1 ⊓ Tilde D FullAdeleRing) ≠ 0 := by
  obtain ⟨C, c, all⟩ := GaussianFoundations.Ideles.exists_compact (K := F)
  let π := Units.map (Away.proj (K := F) ∅).toMonoidHom
  let ι := Units.map (algebraMap F FullAdeleRing).toMonoidHom
  have fin := FullAdeleRing.finite (((c.image (f := π) (Units.continuous_map Away.continuous_proj)).prod (isCompact_level (B := D) (S := ∅) (N := 1))).image
    (f := fun x => reducedNorm₂ (central x.1 * x.2).1) (continuous_reducedNorm₃.comp (Units.continuous_val.comp (continuous_central.fst'.mul continuous_snd))))
  have this (h : ↥(steady 1 ⊓ Tilde D FullAdeleRing)) : ∃ (a : fin.toFinset) (b : _), algebraMap F FullAdeleRing a = reducedNorm₂ (central (ι b) * h.1).1 := by
    obtain ⟨_, ⟨-, z, k, m, rfl⟩, rat⟩ := h
    obtain ⟨δ, g, o⟩ := mem_Gt.1 rat
    obtain ⟨b, mem⟩ := all (Away.idele z) ((pow_eq_one_iff_of_nonneg (inorm_pos _).le n_ne_zero).1 (by
      simpa [modulus_level m, modulus_central_eq] using congrArg modulus o.symm))
    obtain ⟨a, e⟩ := mem_tilde_iff_nrd.1 (mul_mem (unitOf_central b ▸ unitAddr_mem_Gt _) rat)
    exact ⟨⟨a, fin.mem_toFinset.2 ⟨(ι b * z, k), ⟨⟨_, mem, by
      rw [map_mul, mul_comm]; exact congrArg₂ _ (Units.ext rfl) (Units.ext (by simp [π, Away.val_idele, FullAdeleRing.idem]))⟩, m⟩,
      by simpa only [map_mul central, mul_assoc] using e⟩⟩, b, e.symm⟩
  choose a b eq using this
  have : Finite (_ ⧸ idle.subgroupOf (steady 1 ⊓ Tilde D FullAdeleRing)) := .of_injective (a ·.out) fun p q (e : a _ = a _) => by
    rw [← p.out_eq', ← q.out_eq']
    have : unitReducedNorm (central (ι (b p.out)) * p.out.1) = unitReducedNorm (central (ι (b q.out)) * q.out.1) := Units.ext (by rw [val_unitNrd, val_unitNrd, ← eq, ← eq, e])
    refine QuotientGroup.eq.2 ⟨b p.out / b q.out, show unitReducedNorm (central (ι _)) = unitReducedNorm (p.out.1⁻¹ * q.out.1) from ?_⟩
    simp only [map_mul, map_div, map_inv, inv_mul_eq_div] at this ⊢
    exact div_eq_div_iff_mul_eq_mul.2 (this.trans (mul_comm ..))
  exact Subgroup.index_ne_zero_of_finite

theorem exists_auto (level : ∀ᶠ h in deeply, h ∈ V) (cont : Continuous f) (same : ∀ {δ s} {x y : NormOneGroup D FullAdeleRing}, s ∈ central.range ⊔ V → Alg.unitOf FullAdeleRing δ * x.1 * s = y.1 → f x = f y) :
    ∃ φ, IsAuto φ ∧ (∀ g, ∀ k ∈ V, φ (g * k) = φ g) ∧ (fun x : NormOneGroup D FullAdeleRing => φ x) = f := by
  obtain ⟨N, pos, le⟩ := deeply_iff.1 level
  let S := central.range ⊔ V
  let R (y) (x : NormOneGroup D FullAdeleRing) := ∃ δ, ∃ s ∈ S, Alg.unitOf FullAdeleRing δ * x.1 * s = y
  obtain ⟨φ, val, zero⟩ : ∃ φ : _ → ℂ, (∀ {y x}, R y x → φ y = f x) ∧ ∀ {y}, (¬∃ x, R y x) → φ y = 0 := by
    choose! σ spec using fun y (h : ∃ x, R y x) => h
    refine ⟨Set.indicator {y | ∃ x, R y x} (f ∘ σ), fun {y x} r => (Set.indicator_of_mem (s := {y | ∃ x, R y x}) ⟨x, r⟩ _).trans ?_,
      fun h => Set.indicator_of_notMem (s := {y | ∃ x, R y x}) h _⟩
    obtain ⟨δ, s, m, e⟩ := spec y ⟨x, r⟩
    have ⟨δ', s', m', e'⟩ := r
    refine same (δ := δ'⁻¹ * δ) (mul_mem m (inv_mem m')) ?_
    simpa only [map_mul, map_inv, mul_assoc, inv_mul_cancel_left, mul_inv_cancel, mul_one] using congr((Alg.unitOf FullAdeleRing δ')⁻¹ * $(e.trans e'.symm) * s'⁻¹)
  have move {y x} (δ) {s} (m : s ∈ S) : R y x → R (Alg.unitOf FullAdeleRing δ * y * s) x := fun ⟨δ', s', m', e⟩ => ⟨δ * δ', _, mul_mem m' m, by simp only [← e, map_mul, mul_assoc]⟩
  have slide {y x} : R y x → ∃ s, ∀ g : NormOneGroup D FullAdeleRing, R (y * g) (x * G.conj s g) := fun ⟨δ, s, m, e⟩ => ⟨s, fun _ => ⟨δ, s, m, by simp [← e, mul_assoc]⟩⟩
  have inv (δ y) {s} (m : s ∈ S) : φ (Alg.unitOf FullAdeleRing δ * y * s) = φ y := by
    obtain ⟨x, r⟩ | h := em (∃ x, R y x)
    · rw [val r, val (move δ m r)]
    · rw [zero h, zero fun ⟨x, r⟩ => h ⟨x, by simpa [mul_assoc] using move δ⁻¹ (inv_mem m) r⟩]
  have right (y) {s} (m : s ∈ S) : φ (y * s) = φ y := by simpa using inv 1 y m
  refine ⟨φ, ⟨continuous_of_steady pos (fun g _ m => right g (Subgroup.mem_sup_right (le m))) fun y => ?_, fun δ g => by simpa using inv δ g S.one_mem,
    fun z g => (commute_central z g).eq ▸ right g (Subgroup.mem_sup_left ⟨z, rfl⟩)⟩, fun g _ m => right g (Subgroup.mem_sup_right m), funext fun _ => val ⟨1, 1, S.one_mem, by simp⟩⟩
  obtain ⟨x, r⟩ | h := em (∃ x, R y x)
  · obtain ⟨s, r⟩ := slide r
    exact (cont.comp ((G.continuous_conj continuous_const continuous_id).const_mul x)).congr fun g => (val (r g)).symm
  · exact continuous_zero.congr fun g => (zero fun ⟨x, r⟩ => h <| let ⟨s, r⟩ := slide r; ⟨x * G.conj s g⁻¹, by simpa using r g⁻¹⟩).symm

variable (N : Nest U.group V) (le : V ≤ flat ⊓ powers) (t : IsTest U e) (per : Periods V e)
include N t per

theorem apply_turn_mul_eq (mem : f ∈ image e) (rat : h ∈ Tilde D FullAdeleRing) (m : k ∈ V) (i : k ∈ idle) : f (turn (h * k) x) = f (turn h x) := by
  obtain ⟨b, eq⟩ := i
  obtain ⟨g, rfl⟩ : ∃ g : NormOneGroup D FullAdeleRing, central (b.map (algebraMap F FullAdeleRing).toMonoidHom) * g.1 = k := ⟨⟨_, (MonoidHom.eq_iff _).1 eq.symm⟩, mul_inv_cancel_left ..⟩
  obtain ⟨δ, o⟩ := exists_turn rat x
  rw [apply_turn (y := turn h x * g) (isPeriodic t.isFinite.integrable mem) (δ * b.map (algebraMap F D).toMonoidHom) (by
    rw [map_mul, unitOf_central, ← mul_assoc x.1, ← o, Subgroup.coe_mul, mul_assoc, mul_assoc, (commute_central ..).left_comm])]
  obtain ⟨f, -, rfl⟩ := (mem_image t.isFinite.integrable).1 mem
  simpa only [conv, mul_assoc] using t.integral_mul_left (per g ((mul_mem_cancel_left (central_of N.level
    ((mul_mem_cancel_right (Model.mem_units g)).1 (U.le_units (N.le m))))).1 m)) fun y => f (turn h x * y)

theorem sum_turn {T : Subgroup (Full D)ˣ} (a : T ≤ V) (b : T ≤ Tilde D FullAdeleRing) {ι : Type} [Fintype ι] (σ : ι → T) (s : T) (τ : ι ≃ ι)
    (perm : ∀ i, (QuotientGroup.mk (σ (τ i)) : T ⧸ idle.subgroupOf T) = QuotientGroup.mk (s * σ i)) (mem : f ∈ image e) {δ} (eq : Alg.unitOf FullAdeleRing δ * x.1 * s.1 = y.1) :
    ∑ i, f (turn (σ i).1 y) = ∑ i, f (turn (σ i).1 x) := Fintype.sum_equiv τ _ _ fun i => by
  obtain ⟨γ, o⟩ := exists_turn (mul_mem (b s.2) (b (σ i).2)) x
  rw [← apply_turn_mul_eq (h := (σ (τ i)).1) (k := ((σ (τ i))⁻¹ * (s * σ i)).1) N t per mem (b (σ (τ i)).2) (a (Subtype.prop _)) (Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 (perm i))),
    ← Subgroup.coe_mul, mul_inv_cancel_left, Subgroup.coe_mul]
  exact apply_turn (isPeriodic t.isFinite.integrable mem) (δ * γ) (by rw [map_mul, mul_assoc, o, ← eq]; simp only [mul_assoc])

include le

theorem exists_turns : ∃ Q : Turns U, (∀ i, Q.h i ∈ V ∧ Q.h i ∈ Tilde D FullAdeleRing) ∧ ∀ f ∈ image e, ∀ {δ s} {x y : NormOneGroup D FullAdeleRing}, s ∈ V → Alg.unitOf FullAdeleRing δ * x.1 * s = y.1 →
    ∑ i, f (turn (Q.h i) x) = ∑ i, f (turn (Q.h i) y) := by
  obtain ⟨T, iff, fin⟩ : ∃ T : Subgroup (Full D)ˣ, (∀ {h}, h ∈ T ↔ h ∈ V ∧ h ∈ Tilde D FullAdeleRing) ∧ idle.relIndex T ≠ 0 := ⟨_, Subgroup.mem_inf,
    Subgroup.relIndex_ne_zero_trans relIndex_fixingSubgroup_ne_zero (Subgroup.relIndex_inter_ne_zero (mt (Subgroup.relIndex_eq_zero_of_le_right N.le) (U.finite one_ne_zero).1) _)⟩
  let H := idle.subgroupOf T
  have := H.fintypeOfIndexNeZero fin
  let σ : (T ⧸ H) ⊕ (T ⧸ H) → T := Sum.elim (·.out) (·.out⁻¹)
  have is (h : T) : IsTurn h.1 := let ⟨m, rat⟩ := iff.1 h.2
    ⟨U.le_units (N.le m), (mem_tilde_iff_nrd.1 rat).imp fun a e => ⟨e, fun v l => by simpa [e] using (le m).2 v (mem_primesOverEll.2 l)⟩, mem_flat.1 (le m).1⟩
  refine ⟨⟨_, fun i => (σ i).1, fun i => N.le (iff.1 (σ i).2).1, fun i => is _, .sumComm .., by simp [σ]⟩, fun i => iff.1 (σ i).2, fun f mem δ s x y m eq => ?_⟩
  lift s to T using iff.2 ⟨m, (mul_mem_cancel_left (mul_mem (unitAddr_mem_Gt δ) (G_le_Gt x.2))).1 (eq ▸ G_le_Gt y.2)⟩
  exact (sum_turn N t per (fun _ m => (iff.1 m).1) (fun _ m => (iff.1 m).2) σ s (.sumCongr (.mulLeft (s : T ⧸ H)) (.mulRight (s : T ⧸ H)⁻¹)) (by simp [σ, H]) mem eq).symm

theorem exists_extension : ∃ Q : Turns U, (∀ i, Q.h i ∈ V) ∧ ∀ f ∈ Q.image e, ∃ φ ∈ fixedBy V, res (op e (op e φ)) = f := by
  obtain ⟨Q, mem, same⟩ := exists_turns N le t per
  have i := t.isFinite.integrable
  refine ⟨Q, fun i => (mem i).1, ?_⟩
  rintro _ ⟨_, m, rfl⟩
  obtain ⟨_, once, rfl⟩ := exists_conv t m
  obtain ⟨f, twice, rfl⟩ := exists_conv t once
  have p := isPeriodic i twice
  have : (central (B := D) (R := FullAdeleRing)).range.Normal := ⟨by rintro _ ⟨z, rfl⟩ g; exact ⟨z, (commute_central z g).symm.mul_inv_cancel.symm⟩⟩
  obtain ⟨φ, a, fix, eq⟩ := exists_auto (f := fun x => ∑ i, f (turn (Q.h i) x)) N.level (continuous_finsetSum _ fun i _ => (isPeriodic_turn p (mem i).2).1) fun {δ s x y} m eq => by
    obtain ⟨_, ⟨z, rfl⟩, k, l, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 m
    obtain ⟨h, rfl⟩ := unitNrd_surjective (B := D) z
    obtain ⟨u, w, e⟩ := U.onto (CM.det h)
    obtain ⟨γ, g, rfl⟩ := exists_of_det e
    refine same f twice (δ := δ * (γ.map baseReducedNorm).map (algebraMap F D).toMonoidHom)
      (mul_mem (central_of (z := unitReducedNorm u) N.level fun v m => by simpa using congrArg (· ^ n) (U.le_units w v m)) l) (.trans ?_ eq)
    rw [map_mul, unitOf_central, map_mul unitReducedNorm, map_mul unitReducedNorm, G.unitReducedNorm_eq_one, one_mul, map_mul, (commute_central _ x.1).right_comm,
      show unitReducedNorm (Alg.unitOf FullAdeleRing γ) = (γ.map baseReducedNorm).map (algebraMap F FullAdeleRing).toMonoidHom from Units.ext (reducedNorm_of₂ _)]
    simp only [mul_assoc]
  have comm {f} (p : IsPeriodic f) : conv e (fun x => ∑ i, f (turn (Q.h i) x)) = fun x => ∑ i, conv e f (turn (Q.h i) x) := funext fun x => by
    simp only [conv_turn t p (Q.mem _) (mem _).2]
    simpa only [conv, Finset.mul_sum] using integral_finsetSum _ fun j _ => (isPeriodic_turn p (mem j).2).integrable i x
  have step (φ) : res (op e φ) = conv e (res φ) := funext fun x => congrFun (val_op i φ) x
  refine ⟨⟨φ, a⟩, fun k m => Subtype.ext (funext (fix · k m)), ?_⟩
  rw [step, step, show res ⟨φ, a⟩ = _ from eq, comm p, comm (p.conv i)]
  ext; simp

end SteinbergForms.Definite.Wang.Signs

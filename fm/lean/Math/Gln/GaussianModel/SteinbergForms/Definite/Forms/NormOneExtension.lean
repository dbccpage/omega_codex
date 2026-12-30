import Gln.GaussianModel.SteinbergForms.Definite.Forms.Pairing

noncomputable section
namespace SteinbergForms.Definite.Forms
open GaussianFoundations.Ideles Filter Topology MeasureTheory Crossing
variable [Datum] {N : ℕ} {U : Wide} {e : LeafGroup → ℝ} {φ : (Full D)ˣ → ℂ} {k : (Full D)ˣ}

theorem eventually_unitReducedNorm_eq (h : (Full D)ˣ) : ∀ᶠ g in 𝓝 h, ∀ a, algebraMap F FullAdeleRing a = reducedNorm₂ g.1 → unitReducedNorm g = unitReducedNorm h := by
  obtain ⟨C, c, m⟩ := exists_compact_mem_nhds (reducedNorm₂ h.1)
  filter_upwards [(continuous_reducedNorm₃.comp Units.continuous_val).tendsto h
    (inter_mem m ((((FullAdeleRing.finite c).image (algebraMap F FullAdeleRing)).sdiff (t := {reducedNorm₂ h.1})).isClosed.compl_mem_nhds (by simp)))] with g k a e
  exact Units.ext (by_contra fun ne => k.2 ⟨⟨a, by rw [Set.mem_preimage, e]; exact k.1, e⟩, ne⟩)

theorem eventually_mul_steady (pos : N ≠ 0) {V} (nhd : V ∈ 𝓝 (1 : NormOneGroup D FullAdeleRing)) : ∀ᶠ y in 𝓝 (1 : (Full D)ˣ), ∃ g ∈ V, ∃ h ∈ steady N, g.1 * h = y := by
  obtain ⟨A, a, sub⟩ := (mem_nhds_subtype ..).1 nhd
  obtain ⟨W, w, div⟩ := exists_nhds_split_inv (inter_mem (f := 𝓝 1) a (eventually_unitReducedNorm_eq 1))
  have o := (isOpenMap_det pos).image_mem_nhds (continuous_subtype_val.tendsto (1 : steady N) w)
  rw [OneMemClass.coe_one] at o
  filter_upwards [w, Crossing.continuous_det.tendsto 1 o]
  rintro y m ⟨h, mem, e⟩
  obtain ⟨δ, x, e⟩ := exists_of_det (h := h.1) (h' := y) e
  have k := div y m h.1 mem
  refine ⟨⟨y / h.1, (k.2 (baseReducedNorm δ.1) ?_).trans unitReducedNorm.map_one⟩, sub k.1, h.1, h.2, div_mul_cancel y h.1⟩
  rw [← e, ← mul_assoc _ x.1, mul_div_cancel_right]; simp

theorem continuous_of_steady (pos : N ≠ 0) (l : ∀ g, ∀ h ∈ steady N, φ (g * h) = φ g) (c : ∀ y, Continuous fun g : NormOneGroup D FullAdeleRing => φ (y * g)) : Continuous φ := by
  refine continuous_iff_continuousAt.2 fun y V nhd => ?_
  rw [← map_mul_left_nhds_one y, mem_map, mem_map]
  filter_upwards [eventually_mul_steady pos ((c y).tendsto' 1 (φ y) (by simp) nhd)]
  rintro _ ⟨g, m, h, s, rfl⟩
  rwa [Set.mem_preimage, Set.mem_preimage, ← mul_assoc, l _ _ s]

theorem modulus_level (m : k ∈ Adelic.level D ∅ N) : modulus k = 1 := by
  obtain ⟨B, b⟩ := ((isCompact_level (B := D) (S := ∅) (N := N)).image continuous_modulus).bddAbove
  have le {k} (m : k ∈ Adelic.level D ∅ N) : modulus k ≤ 1 := not_lt.1 fun l => (pow_unbounded_of_one_lt B l).elim fun j l => l.not_ge (b ⟨_, pow_mem m j, map_pow ..⟩)
  exact (le m).antisymm ((inv_le_one₀ (modulus_pos k)).1 (by simpa using le (inv_mem m)))

variable (e) in
def Period (h : (Full D)ˣ) : Prop := ∃ m : h ∈ NormOneGroup D FullAdeleRing, ∀ u, e (u * Full.toGc ⟨h, m⟩) = e u

theorem Period.mul {h} (a : Period e h) (b : Period e k) : Period e (h * k) :=
  let ⟨m, a⟩ := a; let ⟨m', b⟩ := b
  ⟨mul_mem m m', fun u => by rw [← a u, ← b (u * Full.toGc ⟨h, m⟩), mul_assoc, ← map_mul]; rfl⟩

theorem eventually_period (t : IsTest U e) : ∀ᶠ h in 𝓝 1, ∀ z, ∀ k ∈ Adelic.level D ∅ 1, h = central z * k → h ∈ NormOneGroup D FullAdeleRing → Period e h := by
  obtain ⟨N, pos, l⟩ := t.level
  obtain ⟨A, a, sub⟩ := (mem_nhds_subtype ..).1 (G.eventually_level (B := D) (S := ∅) pos)
  filter_upwards [a] with h a z k m eq one
  have s : Full.Scalar (NormOneGroup.real D ∅ (G.realPart ⟨h, one⟩)).1 := ⟨fun w x => by
    rw [show (realSplit D ∅ w).mat (NormOneGroup.real D ∅ (G.realPart ⟨h, one⟩)).1 = (realSplit D ∅ w).mat h from congr(($(G.realPart_real (B := D) (S := ∅) (G.realPart ⟨h, one⟩)) w).1)]
    have : (realSplit D ∅ w).mat (k.1 - 1) = 0 := congrFun (realMat_eq_zero.2 m.1.1) w
    rw [map_sub, sub_eq_zero, map_one] at this
    rw [eq, Units.val_mul, map_mul, this, mul_one, val_central, Split.mat_algebraMap]; exact Algebra.commute_algebraMap_right .., by simp⟩
  simpa using Period.mul (e := e) ⟨_, (t.central · s)⟩ ⟨_, (l · _ (sub (a := ⟨h, one⟩) a))⟩

theorem exists_deep (hasse : HassePrinciple) (t : IsTest U e) : ∃ N ≠ 0, ∀ k ∈ Adelic.level D ∅ N, ∀ z a, algebraMap F FullAdeleRing a = reducedNorm₂ (central z * k).1 →
    ∃ b : Fˣ, Period e (central (b.map (algebraMap F FullAdeleRing).toMonoidHom) * (central z * k)) := by
  obtain ⟨C, c, all⟩ := GaussianFoundations.Ideles.exists_compact (K := F)
  let π := Units.map (Away.proj (K := F) ∅).toMonoidHom
  let ι := Units.map (algebraMap F FullAdeleRing).toMonoidHom
  have near : ∀ᶠ k in 𝓝 1, ∀ z ∈ π '' C, k ∈ Adelic.level D ∅ 1 → ∀ a, algebraMap F FullAdeleRing a = reducedNorm₂ (central z * k).1 → ∃ b, Period e (central (ι b * z) * k) := by
    refine (c.image (Units.continuous_map Away.continuous_proj)).eventually_forall_of_forall_eventually fun y _ => ?_
    have c (y : FullAdeleRingˣ) : Continuous fun x : (Full D)ˣ × FullAdeleRingˣ => central (y * x.2) * x.1 := by fun_prop
    filter_upwards [((c 1).tendsto' (1, y) _ (by simp)).eventually (eventually_unitReducedNorm_eq (central y)), ((c y⁻¹).tendsto' (1, y) _ (by simp)).eventually (eventually_period t)]
    rintro ⟨k, z⟩ same period m a eq
    simp only [one_mul] at same period m eq ⊢
    replace same := same a eq
    rw [← val_unitNrd, same, val_unitNrd, val_central, reducedNorm_algebraMap₅] at eq
    obtain ⟨b, rfl⟩ := hasse.pow a fun v _ => ⟨Away.fin v (Finset.notMem_empty v) y, by rw [← map_pow, ← eq, Away.fin_algebraMap]⟩
    obtain ⟨b, rfl⟩ : IsUnit b := Ne.isUnit (by rintro rfl; exact (y ^ n).ne_zero (by simpa using eq.symm))
    replace eq : ι b ^ n = y ^ n := Units.ext (by simpa [ι] using eq)
    have one : central (ι b⁻¹ * y) ∈ NormOneGroup D FullAdeleRing := mem_G.2 (by
      rw [val_central, reducedNorm_algebraMap₅, ← Units.val_pow_eq_pow_val, mul_pow, map_inv, inv_pow, eq, inv_mul_cancel]; rfl)
    have := Period.mul ⟨one, fun u => t.central u ⟨fun w x => by simp only [val_central, Split.mat_algebraMap, Algebra.commute_algebraMap_right],
      fun v _ x => by simp only [val_central, Addr.fin_algebraMap, Algebra.commute_algebraMap_right]⟩⟩
      (period _ k m rfl (by rw [NormOneGroup, MonoidHom.mem_ker, map_mul central, mul_assoc, map_mul, same]; simp))
    exact ⟨b⁻¹, by simpa [mul_assoc] using this⟩
  refine (exists_level_subset near).imp fun N => .imp_right fun sub k m z a eq => ?_
  obtain ⟨δ, g, o⟩ := mem_Gt.1 (mem_tilde_iff_nrd.2 ⟨a, eq.symm⟩)
  obtain ⟨b, mem⟩ := all (Away.idele z) ((pow_eq_one_iff_of_nonneg (inorm_pos _).le n_ne_zero).1 (by
    simpa [modulus_level m, modulus_central_eq] using congrArg modulus o.symm))
  obtain ⟨c, p⟩ := sub m (ι b * z) ⟨_, mem, by
    rw [map_mul, mul_comm]; exact congrArg₂ _ (Units.ext rfl) (Units.ext (by simp [π, Away.val_idele, FullAdeleRing.idem]))⟩ (level_le (one_dvd N) m) (b ^ n * a) (by
    simp [eq, ι, mul_assoc])
  exact ⟨c * b, by simpa only [map_mul, mul_assoc] using p⟩

theorem exists_extend (hasse : HassePrinciple) (t : IsTest U e) : ∃ N ≠ 0, ∀ f ∈ image e,
    ∃ φ, IsAuto φ ∧ (∀ g, ∀ k ∈ Adelic.level D ∅ N, φ (g * k) = φ g) ∧ (fun x : NormOneGroup D FullAdeleRing => φ x) = f := by
  classical
  obtain ⟨N, pos, deep⟩ := exists_deep hasse t
  refine ⟨N, pos, fun f mem => ?_⟩
  have i := t.isFinite.integrable
  have : (central (B := D) (R := FullAdeleRing)).range.Normal := ⟨by rintro _ ⟨z, rfl⟩ g; exact ⟨z, (commute_central z g).symm.mul_inv_cancel.symm⟩⟩
  let S := central.range ⊔ Adelic.level D ∅ N
  have same {δ s} {x y : NormOneGroup D FullAdeleRing} (m : s ∈ S) (eq : Alg.unitOf FullAdeleRing δ * x.1 * s = y.1) : f x = f y := by
    obtain ⟨_, ⟨z, rfl⟩, k, l, o⟩ := Subgroup.mem_sup_of_normal_left.1 m
    obtain ⟨b, one, p⟩ := o ▸ deep k l z (baseReducedNorm δ⁻¹.1) (by
      rw [o]; simpa [-Units.val_inv_eq_inv_val, ← map_inv] using congr(reducedNorm₂ $(eq_inv_mul_of_mul_eq ((mul_assoc ..).symm.trans eq)).1).symm)
    have e : Alg.unitOf FullAdeleRing (δ * (b.map (algebraMap F D).toMonoidHom)⁻¹) * (x * ⟨_, one⟩ : NormOneGroup D FullAdeleRing) = y := by
      rw [map_mul, map_inv, show Alg.unitOf FullAdeleRing (b.map (algebraMap F D).toMonoidHom) = central (b.map (algebraMap F FullAdeleRing).toMonoidHom) from Units.ext (Alg.of_algebraMap _),
        Subgroup.coe_mul, ← (commute_central _ x.1).left_comm, mul_assoc, inv_mul_cancel_left, ← mul_assoc, eq]
    obtain ⟨γ, rfl⟩ : ∃ γ, NormOneGroup.of FullAdeleRing γ * (x * ⟨_, one⟩) = y :=
      ⟨⟨_, (unitAddr_mem_G (R := FullAdeleRing)).1 ((Subgroup.mul_mem_cancel_right _ (Subtype.prop _)).1 (e ▸ y.2))⟩, Subtype.ext e⟩
    rw [(isPeriodic i mem).2]
    obtain ⟨f, -, rfl⟩ := (mem_image i).1 mem
    simpa only [conv, mul_assoc x] using (t.integral_mul_left p fun y => f (x * y)).symm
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
  refine ⟨φ, ⟨continuous_of_steady pos (fun g _ ⟨_, z, k, m, e⟩ => right g (e ▸ Subgroup.mul_mem_sup ⟨z, rfl⟩ m)) fun y => ?_, fun δ g => by simpa using inv δ g S.one_mem,
    fun z g => (commute_central z g).eq ▸ right g (Subgroup.mem_sup_left ⟨z, rfl⟩)⟩, fun g _ m => right g (Subgroup.mem_sup_right m), funext fun _ => val ⟨1, 1, S.one_mem, by simp⟩⟩
  obtain ⟨x, r⟩ | h := em (∃ x, R y x)
  · obtain ⟨s, r⟩ := slide r
    exact ((isPeriodic i mem).1.comp ((G.continuous_conj continuous_const continuous_id).const_mul x)).congr fun g => (val (r g)).symm
  · exact continuous_zero.congr fun g => (zero fun ⟨x, r⟩ => h <| let ⟨s, r⟩ := slide r; ⟨x * G.conj s g⁻¹, by simpa using r g⁻¹⟩).symm

end SteinbergForms.Definite.Forms

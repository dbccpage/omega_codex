import Gln.GaussianModel.Varieties.Jets.Taylor
import Gln.GaussianModel.Varieties.Jets.ShortExact

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Jets
open RamanujanBound RamanujanBound.Variety Finset Function TensorProduct CategoryTheory

variable {k : Type} [CommRing k] {X Y : Variety k} {S T : Blocks} (p : Map Y X) [p.Linear]

local notation "𝔵" => Map.ring (Variety.fst X X)
local notation "𝔶" => Map.ring (Variety.snd X X)

abbrev cross : Map (X.prod Y) (X.prod X) := (X.fst Y).pair (p.comp (X.snd Y))

theorem pair_fst {W : Variety k} (f : Map W X) (g : Map W Y) [f.Linear] [g.Linear] (a) : (f.pair g).ring ((X.fst Y).ring a) = f.ring a :=
  Algebra.TensorProduct.productMap_left_apply ..

theorem pair_snd {W : Variety k} (f : Map W X) (g : Map W Y) [f.Linear] [g.Linear] (a) : (f.pair g).ring ((X.snd Y).ring a) = g.ring a :=
  Algebra.TensorProduct.productMap_right_apply ..

theorem cross_snd (a) : (cross p).ring (𝔶 a) = (X.snd Y).ring (p.ring a) := pair_snd ..

theorem cross_deg (g h) : (cross p).deg (g, h) = (g, p.deg h) := Prod.fst_add_snd (g, p.deg h)

namespace FirstVariableOperator
variable (D : FirstVariableOperator X)

theorem exists_along : ∃ Φ : (X.prod Y).A →+ Y.A, ∀ b r, Φ ((X.snd Y).ring b * (cross p).ring r) = b * p.ring (D.hom r) := by
  let d : X.A →ₗ[k] X.A := ⟨(D.hom.comp (𝔵 : X.A →+ _)).toAddHom, fun c a => show D.hom (𝔵 (c • a)) = c • D.hom (𝔵 a) by
    rw [Algebra.smul_def, Algebra.smul_def, ← D.map_mul, _root_.map_mul, Map.Linear.commutes, Map.Linear.commutes]⟩
  let Φ : (X.prod Y).A →+ Y.A := (lift (LinearMap.mul k Y.A ∘ₗ p.alg.toLinearMap ∘ₗ d)).toAddMonoidHom
  have h (a b) : Φ ((X.snd Y).ring b * (X.fst Y).ring a) = p.ring (D.hom (𝔵 a)) * b := congrArg Φ (show (1 ⊗ₜ b * a ⊗ₜ 1 : X.A ⊗[k] Y.A) = a ⊗ₜ b by simp)
  refine ⟨Φ, fun b r => box_induction (fun a c => ?_) (fun _ _ a b => by simp only [map_add, mul_add, a, b]) r⟩
  rw [(cross p).ring.map_mul, cross_snd, pair_fst, ← mul_assoc, ← _root_.map_mul, h, D.map_mul, _root_.map_mul]; ring

def along : (X.prod Y).A →+ Y.A := (D.exists_along p).choose

theorem along_cross (b r) : D.along p ((X.snd Y).ring b * (cross p).ring r) = b * p.ring (D.hom r) := (D.exists_along p).choose_spec b r

theorem along_mul (b z) : D.along p ((X.snd Y).ring b * z) = b * D.along p z := by
  refine box_induction (fun a c => ?_) (fun _ _ a b => by simp only [map_add, mul_add, a, b]) z
  rw [← mul_assoc, ← _root_.map_mul, ← pair_fst (X.fst Y) (p.comp (X.snd Y)), along_cross, along_cross, mul_assoc]

theorem along_eq {r c} (h : ∀ a, D.hom (𝔵 a * r) = a * c) (z) : D.along p (z * (cross p).ring r) = (p.pair (.id Y)).ring z * p.ring c := by
  refine box_induction (fun a b => ?_) (fun _ _ a b => by simp only [map_add, add_mul, a, b]) z
  rw [(p.pair _).ring.map_mul, pair_fst, pair_snd, mul_assoc, ← pair_fst (X.fst Y) (p.comp (X.snd Y)), ← _root_.map_mul, along_cross, h, _root_.map_mul, mul_assoc]; rfl

variable {D} in
theorem Kills.along {J} (h : D.Kills J) {z} (m : z ∈ J.map (cross p).ring) : D.along p z = 0 := by
  suffices ∀ a, D.along p (a * z) = 0 by simpa using this 1
  refine Submodule.span_induction (Set.forall_mem_image.2 fun r m a => ?_) (by simp) (by simp +contextual [mul_add])
    (fun b _ _ x a => by simpa [mul_assoc] using x (a * b)) m
  rw [D.along_eq p (c := 0) fun a => (h _ (J.mul_mem_left _ m)).trans (mul_zero a).symm, map_zero, mul_zero]

end FirstVariableOperator

section
variable (e : Embedded X S) {χ : Charts S} {s t : S.ι → ℕ}

theorem power_succ (s i) : e.power (s + Pi.single i 1) = e.diag i * e.power s := by
  simp [Embedded.power, pow_add, prod_mul_distrib, Pi.single_apply, -Ideal.one_eq_top, -mul_ite, mul_comm]

theorem power_le (s i) : e.power s ≤ e.diag i ^ s i := Ideal.prod_le_inf.trans (inf_le (mem_univ i))

theorem zeta_mem_power (α) : zeta e χ α ∈ e.power α.ord := Ideal.prod_mem_prod fun i _ => by
  rw [Multi.ord, ← prod_pow_eq_pow_sum]
  exact Ideal.prod_mem_prod fun _ _ => Ideal.pow_mem_pow (minor_mem_diag e i _ _) _

theorem swap_sub_mem (j) {b a} (m : a ∈ X.deg (e.unit b)) : 𝔶 (mon e j b) * 𝔵 a - 𝔵 (mon e j b) * 𝔶 a ∈ ⨆ i, e.diag i := by
  refine e.unit_induction (C := fun b a => 𝔶 (mon e j b) * 𝔵 a - 𝔵 (mon e j b) * 𝔶 a ∈ ⨆ i, e.diag i) (fun c => ?_) (by simp)
    (fun _ _ _ a b => by convert add_mem a b using 1; simp only [map_add]; ring) (fun b i q a _ h => ?_) m
  · rw [show mon e j 0 = 1 by simp [mon], map_one, map_one, Map.Linear.commutes, Map.Linear.commutes, sub_self]; exact zero_mem _
  convert add_mem (Ideal.mul_mem_left _ (𝔶 ((e.system i).val (j i)) * 𝔵 ((e.system i).val q)) h)
    (Ideal.mem_iSup_of_mem i (Ideal.mul_mem_left _ (𝔵 (mon e j b) * 𝔶 a) (minor_mem_diag e i q (j i)))) using 1
  rw [mon_add, show mon e j (Pi.single i 1) = (e.system i).val (j i) by simp [mon, Pi.single_apply]]
  simp only [map_mul, Embedded.minor]; ring

theorem sub_mem_affine (a) : 𝔵 a - 𝔶 a ∈ ⨆ i, affine e i := by
  obtain ⟨a, rfl⟩ := e.surjective a
  rw [← Ideal.Quotient.eq]
  induction a using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.algHom_C, Map.Linear.commutes, Map.Linear.commutes]
  | add _ _ a b => simp only [map_add, a, b]
  | mul_X a v ih => simp only [map_mul, ih]; exact congrArg _ (Ideal.Quotient.eq.2 (Ideal.mem_iSup_of_mem v.1 (diff_mem e v.1 v.2)))

variable {e}

theorem Taylor.kills_thick {w D α} (T : Taylor e χ t w D) (m : α ∈ boundedMultiIndices t) : (D α).Kills (e.thick t) := .iSup fun i r h =>
  T.kills α m i r (Ideal.mem_sup_left (Ideal.pow_le_pow_right (mem_boundedMultiIndices.1 m i) (Ideal.pow_right_mono (diag_le_affine e i) _ h)))

theorem Taylor.kills_leading {w D α} (T : Taylor e χ t w D) (m : α ∈ boundedMultiIndices t) (a) : ∀ q ∈ e.power α.ord, (D α).hom (𝔵 a * q) = a * (D α).hom q := fun q h => by
  rw [← FirstVariableOperator.map_mul, ← sub_eq_zero, ← map_sub, ← sub_mul]
  refine FirstVariableOperator.Kills.iSup (fun i r k => T.kills α m i r (Ideal.mem_sup_left ?_)) _ ((Ideal.iSup_mul ..).le (Ideal.mul_mem_mul (sub_mem_affine e a) h))
  rw [pow_succ']
  exact (Ideal.mul_mono_right ((power_le e _ i).trans (Ideal.pow_right_mono (diag_le_affine e i) _)) k)

theorem FirstVariableOperator.along_leading (D : FirstVariableOperator X) {I : Ideal (X.prod X).A} (h : ∀ a, ∀ q ∈ I, D.hom (𝔵 a * q) = a * D.hom q) {q} (m : q ∈ I.map (cross p).ring) :
    ∀ z, D.along p (z * q) = (p.pair (.id Y)).ring z * D.along p q :=
  Submodule.span_induction (Set.forall_mem_image.2 fun r m z => by rw [D.along_eq p (h · r m), ← one_mul ((cross p).ring r), D.along_eq p (h · r m), map_one, one_mul])
    (by simp only [mul_zero, map_zero, implies_true]) (fun _ _ _ _ a b z => by simp only [mul_add, map_add, a, b])
    (fun c _ _ a z => by rw [smul_eq_mul, ← mul_assoc, a, a, _root_.map_mul, mul_assoc]) m

theorem Taylor.leading {w D α β} (T : Taylor e χ t w D) (m : α ∈ boundedMultiIndices t) (h : β.ord = α.ord) (a) :
    (D α).hom (𝔵 a * zeta e χ β) = a * (mon e χ.axis α.ord * if α = β then w else 0) := by
  let K := ⨆ i, affine e i ^ (α.ord i + 1) ⊔ .span {diff e i (χ i).axis}
  rw [← T.dual α m, ← (D α).map_mul, ← (D α).map_mul, ← sub_eq_zero, ← map_sub]
  refine FirstVariableOperator.Kills.iSup (T.kills α m) _ (Ideal.Quotient.eq (I := K) |>.1 ?_)
  have z (i) : Ideal.Quotient.mk K (diff e i (χ i).axis) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_iSup_of_mem i (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
  have : Ideal.Quotient.mk K (zeta e χ β) = Ideal.Quotient.mk K (𝔶 (mon e χ.axis β.ord) * mono e χ β) := by
    simp only [zeta, mono, mon, minor_eq, map_prod, map_pow, map_sub, map_mul, z, mul_zero, sub_zero, mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, Multi.ord]
  rw [map_mul, this, h, ← map_mul, Ideal.Quotient.eq, ← sub_mul, mul_left_comm]
  refine K.mul_mem_left _ (Ideal.Quotient.eq (I := Submodule.comap (LinearMap.mulRight _ (mono e χ β)) K) |>.1 ?_)
  refine Ideal.Quotient.eq.2 (SetLike.le_def.1 (iSup_le fun i r m => (Ideal.mem_iSup_of_mem i (Ideal.mem_sup_left ?_) : r * mono e χ β ∈ K)) (sub_mem_affine e a))
  rw [pow_succ', ← h, Multi.ord, ← prod_pow_eq_pow_sum]
  exact Ideal.mul_mem_mul m (Ideal.prod_mem _ (mem_univ i) (Ideal.prod_mem_prod fun _ _ => Ideal.pow_mem_pow (diff_mem e _ _) _))

variable (e χ) in
theorem exists_generates : ∃ n : ℕ, ∀ s, ∀ q ∈ e.power s, (∏ i, (𝔵 ((e.system i).val (χ i).axis) * 𝔶 (den e χ i)) ^ (n * s i)) * q ∈
    Ideal.span (zeta e χ '' {α | α.ord = s}) ⊔ (⨆ i, e.diag i) * e.power s := by
  have this (i) (j : _ × _) := Filter.eventually_atTop.2 ((exists_conormal e χ i j.1 j.2).imp fun n h m (l : n ≤ m) =>
    Ideal.mem_of_dvd _ (mul_dvd_mul_right (pow_dvd_pow _ l) _) h)
  refine (Filter.eventually_all.2 fun i => Filter.eventually_all.2 (this i)).exists.imp fun n one s => Ideal.span_singleton_mul_le_iff.1 ?_
  simp only [pow_mul]
  obtain ⟨h, q⟩ : ∃ h : S.ι → _, ∀ i, (𝔵 ((e.system i).val (χ i).axis) * 𝔶 (den e χ i)) ^ n = h i := ⟨_, fun _ => rfl⟩
  simp only [q] at one ⊢
  induction s using steps with
  | zero => exact le_sup_of_le_left (le_top.trans (Eq.ge ((Ideal.eq_top_iff_one _).2 (Ideal.subset_span ⟨0, by ext; simp [Multi.ord], by simp [zeta]⟩))))
  | succ s i ih =>
    replace one : Ideal.span {h i} * e.diag i ≤ Ideal.span (.range fun r => e.minor i ((χ i).free r) (χ i).axis) ⊔ e.diag i ^ 2 :=
      Ideal.span_singleton_mul_le_iff.2 fun _ m => (Submodule.mem_comap (f := LinearMap.mulLeft (X.prod X).A (h i))).1 <|
        Ideal.span_le.2 (Set.range_subset_iff.2 fun j => by exact one i j) m
    rw [show ∏ l, h l ^ (s + Pi.single i 1 : S.ι → ℕ) l = h i * ∏ l, h l ^ s l by simp [pow_add, prod_mul_distrib, Pi.single_apply, -mul_ite, mul_comm],
      power_succ, ← Ideal.span_singleton_mul_span_singleton, mul_mul_mul_comm]
    refine (Ideal.mul_mono_right ih).trans ((Ideal.mul_sup ..).trans_le (sup_le ((Ideal.mul_mono_left one).trans ?_) ?_))
    · rw [Ideal.sup_mul, sq, mul_assoc]
      refine sup_le_sup ((Ideal.span_mul_span ..).trans_le (Ideal.span_mono ?_))
        (Ideal.mul_mono (le_iSup _ i) (Ideal.mul_mono_right (Ideal.span_le.2 (Set.forall_mem_image.2 fun α h => h ▸ zeta_mem_power e α))))
      rintro _ ⟨_, ⟨r, rfl⟩, _, ⟨α, rfl, rfl⟩, rfl⟩
      refine ⟨α + Pi.single i (Pi.single r 1), funext fun l => ?_, ?_⟩
      · obtain rfl | n := eq_or_ne l i
        exacts [by simp [Multi.ord, sum_add_distrib], by simp [Multi.ord, n]]
      · simp only [zeta, Pi.add_apply, pow_add, prod_mul_distrib]
        rw [mul_comm, Fintype.prod_eq_single i (by simp +contextual)]
        simp [Pi.single_apply]
    · rw [mul_assoc]
      exact le_sup_of_le_right ((Ideal.mul_le_inf.trans inf_le_right).trans (mul_left_comm ..).le)

theorem prod_pow_notMem {A ι : Type} [CommRing A] [Fintype ι] {Q : Ideal A} [Q.IsPrime] {a : ι → A} (h : ∀ i, a i ∉ Q) (n : ι → ℕ) : ∏ i, a i ^ n i ∉ Q :=
  Q.primeCompl.prod_mem fun i _ => Q.primeCompl.pow_mem (h i) _

theorem mon_notMem {Q : Ideal X.A} [Q.IsPrime] (h : ∀ i, den e χ i ∉ Q) (v) : mon e χ.axis v ∉ Q :=
  prod_pow_notMem (fun i m => h i (Q.mem_of_dvd (axis_dvd_den i) m)) v

end

variable [e : Embedded X S] [base : Base X]

omit base in
theorem Base.noetherian (base : Base X) : IsNoetherianRing k := have := base.principal; inferInstance

theorem exists_den {Q : Ideal X.A} [Q.IsPrime] {i j} (n : (e.system i).val j ∉ Q) : ∃ χ : Chart (S.factor i), χ.f.aeval (e.system i).val ∉ Q := by
  let φ := algebraMap X.A Q.ResidueField
  have n : (fun j => φ ((e.system i).val j)) ≠ 0 := fun h => n (Ideal.algebraMap_residueField_eq_zero.1 (congrFun h j))
  obtain ⟨f, a, b, c⟩ := base.jacobian i _ _ n (aeval_map_system_eqs_eq_zero e φ i)
  exact (exists_chart n (aeval_map_system_eqs_eq_zero e φ i) a b c).imp fun χ h m => h ((map_aeval_int ..).trans (Ideal.algebraMap_residueField_eq_zero.2 m))

theorem exists_charts {Q : Ideal (X.prod X).A} [q : Q.IsPrime] (n : ¬ (X.prod X).irr ≤ Q) (l : ⨆ i, e.diag i ≤ Q) :
    ∃ χ : Charts S, (∀ i, den e χ i ∉ Q.comap 𝔶) ∧ ∀ v, mon e χ.axis v ∉ Q.comap 𝔵 := by
  have ex (f : Map (X.prod X) X) (i) : ∃ j, (e.system i).val j ∉ Q.comap f.ring := by
    by_contra! h
    exact n (f.irr_le.trans (q.radical_le_iff.2 (Ideal.map_le_iff_le_comap.2 (e.irr_le_iff.2 ⟨i, h⟩))))
  choose χ h using fun i => exists_den (ex (X.snd X) i).choose_spec
  refine ⟨χ, h, prod_pow_notMem fun i m => ?_⟩
  obtain ⟨j, n⟩ := ex (X.fst X) i
  exact q.mul_notMem n (fun m => h i (Ideal.mem_of_dvd _ (axis_dvd_den (χ := χ) i) m))
    ((Q.sub_mem_iff_left (Q.mul_mem_right _ m)).1 (l (Ideal.mem_iSup_of_mem i (minor_mem_diag e i j _))))

theorem exists_mul_mem_layer {s g q} (hq : q ∈ (X.prod Y).deg g) (m : q ∈ (e.power s).map (cross p).ring) 
    (m' : ∀ χ w D, Taylor e χ (s + 1) w D → ∀ α ∈ boundedMultiIndices (s + 1), α.ord = s → (D α).along p q = 0)
    (z : (X.prod Y).Point) : ∃ h ∉ z.ideal, h * q ∈ ((⨆ i, e.diag i) * e.power s).map (cross p).ring := by
  set Δ := ⨆ i, e.diag i
  by_cases l : Δ.map (cross p).ring ≤ z.ideal
  swap
  · obtain ⟨h, a, n⟩ := SetLike.not_le_iff_exists.1 l
    exact ⟨h, n, Ideal.map_mul (cross p).ring .. ▸ Ideal.mul_mem_mul a m⟩
  let Q := z.ideal.comap (cross p).ring
  obtain ⟨χ, hy, hx⟩ := exists_charts (Q := Q) ((cross p).irr_not_le z) (Ideal.map_le_iff_le_comap.1 l)
  have hx' (i) : 𝔵 ((e.system i).val (χ i).axis) ∉ Q := fun m => hx 1 (Ideal.prod_mem _ (mem_univ i) (Ideal.pow_mem_of_mem (Q.comap 𝔵) m _ one_pos))
  let φ := (algebraMap _ z.Ring).comp (cross p).ring
  have loc (J : Ideal _) (a) : algebraMap _ z.Ring a ∈ J.map φ ↔ ∃ h ∉ z.ideal, h * a ∈ J.map (cross p).ring := by
    rw [← Ideal.map_map]; exact IsLocalization.algebraMap_mem_map_algebraMap_iff z.ideal.primeCompl ..
  obtain ⟨h, n, sum⟩ : ∃ h ∉ z.ideal, h * q ∈ (Ideal.span (zeta e χ '' {α | α.ord = s}) ⊔ Δ * e.power s).map (cross p).ring := by
    obtain ⟨n, gen⟩ := exists_generates e χ
    refine ⟨_, prod_pow_notMem (Q := Q) (fun i => Q.primeCompl.mul_mem (hx' i) (hy i)) (n * s ·), Ideal.map_mono (Ideal.span_singleton_mul_le_iff.2 (gen s)) ?_⟩
    rw [Ideal.map_mul]
    exact Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _)) m
  obtain ⟨d, n⟩ := not_forall.1 (mt (X.prod Y).O.mem_of_proj_mem n)
  have set : {α : Multi S | α.ord = s} = ({α ∈ boundedMultiIndices (s + 1) | α.ord = s} : Finset _) := by ext; simp +contextual [mem_boundedMultiIndices]
  rw [Ideal.map_sup, Ideal.map_span, Set.image_image, set] at sum
  obtain ⟨_, c', r, hr, sum⟩ := Submodule.mem_sup.1 sum
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' _).1 c'
  replace sum := (congrArg ((X.prod Y).O.proj (d + g)) sum).trans ((X.prod Y).O.proj_smul_right hq ..)
  simp only [map_add, map_sum, fun α => (X.prod Y).O.proj_smul_right ((cross p).map_mem (zeta_mem e χ α)), add_sub_cancel_right] at sum
  replace hr := (X.prod Y).O.proj_mem_of_mem hr (d + g)
  refine (loc _ q).1 ((Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units _ (⟨_, n⟩ : z.ideal.primeCompl))).1 ?_)
  rw [← map_mul, ← smul_eq_mul _ q, ← sum, map_add, map_sum]
  refine add_mem (sum_mem fun α hα => ?_) ((loc _ _).2 ⟨1, z.ideal.one_notMem, by rwa [one_mul]⟩)
  obtain ⟨mα, rfl⟩ := mem_filter.1 hα
  have := base.noetherian
  obtain ⟨C, T⟩ := exists_taylor e χ
  obtain ⟨D, T⟩ := T (α.ord + 1)
  replace sum := (congrArg ((D α).along p) sum).trans (((D α).along_leading p (T.kills_leading mα) m _).trans (by rw [m' _ _ _ T α mα rfl, mul_zero]))
  have thick : Δ * e.power α.ord ≤ e.thick (α.ord + 1) := (Ideal.iSup_mul ..).trans_le <|
    iSup_mono fun i => (Ideal.mul_mono_right (power_le e _ i)).trans (pow_succ' ..).ge
  simp only [smul_eq_mul] at sum
  rw [map_add, (T.kills_thick mα).along p (Ideal.map_mono thick hr), add_zero, map_sum, sum_eq_single_of_mem α hα fun β m n =>
    ((D α).along_eq p (T.leading mα (mem_filter.1 m).2) _).trans (by simp [n.symm]), (D α).along_eq p (T.leading mα rfl), ite_eq_left rfl] at sum
  rw [smul_eq_mul, map_mul, Ideal.map_mul]
  refine Ideal.mul_mem_mul ((loc _ _).2 ?_) (Ideal.mem_map_of_mem φ (zeta_mem_power e α))
  generalize d + g - _ = d at sum ⊢
  have hc := (X.prod Y).O.proj_mem d (c α)
  generalize (X.prod Y).O.proj d (c α) = c at hc sum
  obtain ⟨b, swap⟩ : ∃ b, ∀ a ∈ X.deg d.1, 𝔶 (mon e χ.axis b) * 𝔵 a - 𝔵 (mon e χ.axis b) * 𝔶 a ∈ Δ := by
    by_cases m : d.1 ∈ e.cone
    exacts [have ⟨b, h⟩ := e.mem_cone.1 m; ⟨b, fun a m => swap_sub_mem e _ (h ▸ m)⟩, ⟨0, fun a h => by simp [e.eq_zero_of_notMem h m]⟩]
  have : (X.snd Y).ring (p.ring (mon e χ.axis b)) * c - (X.fst Y).ring (mon e χ.axis b) * (X.snd Y).ring ((p.pair (.id Y)).ring c) ∈ Δ.map (cross p).ring := by
    refine prod_induction hc (fun a m y _ => ?_) fun _ _ a b => by convert add_mem a b using 1; simp only [map_add]; ring
    rw [show (a ⊗ₜ y : (X.prod Y).A) = (X.snd Y).ring y * (X.fst Y).ring a from show _ = (1 ⊗ₜ y * a ⊗ₜ 1 : X.A ⊗[k] Y.A) by simp]
    convert Ideal.mul_mem_left _ ((X.snd Y).ring y) (Ideal.mem_map_of_mem (cross p).ring (swap a m)) using 1
    simp only [map_sub, map_mul, pair_fst, pair_snd, Map.id_ring, Map.comp_ring, RingHom.id_apply, RingHom.comp_apply]; ring
  refine ⟨_, (Q.comap 𝔶).primeCompl.mul_mem ((Q.comap 𝔶).primeCompl.mul_mem (mon_notMem hy α.ord)
    (prod_pow_notMem hy fun i => C + 2 * (α.ord + 1) i)) (mon_notMem hy b), ?_⟩
  generalize mon e χ.axis α.ord * _ = w at sum
  convert Ideal.mul_mem_left _ ((X.snd Y).ring (p.ring w)) this using 1
  replace sum := congrArg (X.snd Y).ring sum
  simp only [map_mul, cross_snd, map_zero] at sum ⊢
  linear_combination (X.fst Y).ring (mon e χ.axis b) * sum

omit e base in
theorem good_of_inf {E : X.Mod} {N P Q : Submodule X.A E} [E.Homog N] [E.Homog P] [E.Homog Q] {g} (le : N ≤ P ⊓ Q)
    (h : ∀ d, ∀ m ∈ E.deg d, m ∈ P ⊓ Q → ∀ x : X.Point, ∃ a ∉ x.ideal, a • m ∈ N) (hE : E.Good g) (hN : (E.sub N).Good g) (hS : (E.sub (P ⊔ Q)).Good g) :
    (E.sub Q).Good g := by
  let i := Mod.subMap (𝟙 E) N (P ⊓ Q) le
  have null := (Mod.surjOn_univ i).1 (Mod.surjOn_of_deg i fun x _ d m hm => (h d m hm m.2 x).imp fun _ ⟨n, k⟩ => ⟨n, ⟨_, k⟩, rfl⟩)
  have inf : (E.sub (P ⊓ Q)).Good g := Mod.good₂ (f := i) (g := Mod.toQuot _ i.hom.range) (Submodule.inclusion_injective le) (LinearMap.exact_map_mkQ_range _)
    (Submodule.mkQ_surjective _) hN <| (Mod.good_of_null null).2 <| Mod.quot_deg_eq_bot fun m hm => by
      obtain ⟨n, -, q⟩ := hN.exact' (f := E.incl N) (g := E.toQuot N) (.sub N) hE hm fun a h => (null (Submodule.mkQ _ m) a h).imp fun r z => by
        obtain ⟨n, q⟩ := (Submodule.Quotient.mk_eq_zero _).1 z
        exact (Submodule.Quotient.mk_eq_zero _).2 (Set.mem_of_eq_of_mem (congrArg Subtype.val q.symm) n.2)
      exact ⟨n, Subtype.ext q⟩
  refine (Mod.good_prod.1 (Mod.good₂ (f := Mod.pair (Mod.subMap (𝟙 E) (P ⊓ Q) P fun _ h => h.1) (-Mod.subMap (𝟙 E) (P ⊓ Q) Q fun _ h => h.2))
    (g := Mod.copair (Mod.subMap (𝟙 E) P (P ⊔ Q) fun _ => Submodule.mem_sup_left) (Mod.subMap (𝟙 E) Q _ fun _ => Submodule.mem_sup_right))
    (fun _ _ q => Subtype.ext congr(($q).1.1)) (fun m => ⟨fun z => ?_, fun ⟨n, q⟩ => q ▸ Subtype.ext (add_neg_cancel n.1)⟩)
    (fun m => have ⟨a, b, q⟩ := Submodule.mem_sup'.1 m.2; ⟨(a, b), Subtype.ext q⟩) inf hS)).2
  have z : -m.1.1 = m.2.1 := neg_eq_of_add_eq_zero_right congr(($z).1)
  exact ⟨⟨m.1, m.1.2, neg_mem_iff.1 (z ▸ m.2.2)⟩, Prod.ext rfl (Subtype.ext z)⟩

omit e base in
theorem good_upper {E : X.Mod} {ι : Type} [PartialOrder ι] {P N : ι → Submodule X.A E} (hP : ∀ s, E.Homog (P s)) (hN : ∀ s, E.Homog (N s)) {g} (top : E.Good g)
    (all : ⨆ s, P s = ⊤) (le : ∀ s, N s ≤ P s ⊓ ⨆ r > s, P r)
    (sat : ∀ s d, ∀ m ∈ E.deg d, m ∈ P s → m ∈ ⨆ (r) (_ : ¬ r ≤ s), P r → ∀ x : X.Point, ∃ a ∉ x.ideal, a • m ∈ N s) (F : Finset ι) :
    IsLowerSet (F : Set ι) → (∀ s ∈ F, (E.sub (N s)).Good g) → ∀ (Q) [E.Homog Q], Q = ⨆ s ∉ F, P s → (E.sub Q).Good g := by
  classical
  induction F using Finset.strongInduction with | _ F ih
  intro lower good Q _ q
  obtain rfl | n := F.eq_empty_or_nonempty
  · obtain rfl : Q = ⊤ := by simpa [all] using q
    exact (Mod.good_congr (E.incl ⊤) Submodule.topEquiv.bijective).2 top
  obtain ⟨s, m, max⟩ := F.exists_maximal n
  refine good_of_inf (N := N s) (P := P s) ((le s).trans (inf_le_inf_left _ (q ▸ biSup_mono fun r l k => l.not_ge (max k l.le))))
    (fun d x h k => sat s d x h k.1 (q.trans_le (biSup_mono fun r n l => n (lower l m)) k.2)) top (good s m)
    (ih _ (erase_ssubset m) (fun a b k n => mem_erase.2 ⟨?_, lower k (mem_of_mem_erase n)⟩) (fun _ m => good _ (mem_of_mem_erase m)) _ ?_)
  · rintro rfl; exact ne_of_mem_erase n ((max (mem_of_mem_erase n) k).antisymm k)
  · simp only [q, mem_erase, not_and_or, not_not, iSup_or, iSup_sup_eq, iSup_iSup_eq_left]

omit base in
theorem thick_eq (t : S.ι → ℕ) : e.thick t = ⨆ s ∉ Fintype.piFinset fun i => range (t i), e.power s := le_antisymm
  (iSup_le fun i => le_iSup₂_of_le (Pi.single i (t i)) (fun m => by simpa using Fintype.mem_piFinset.1 m i) (by simp [Embedded.power, Pi.single_apply, -Ideal.one_eq_top]))
  (iSup₂_le fun s n => have ⟨i, l⟩ : ∃ i, t i ≤ s i := by simpa using n
    le_iSup_of_le i ((power_le e s i).trans (Ideal.pow_le_pow_right l)))

omit base in
theorem power_le_thick {r s : S.ι → ℕ} (n : ¬ r ≤ s) : e.power r ≤ e.thick (s + 1) :=
  have ⟨i, k⟩ := not_forall.1 n; le_iSup_of_le i ((power_le e r i).trans (Ideal.pow_le_pow_right (not_le.1 k)))

omit base in
theorem power_zero : e.power 0 = ⊤ := by simp [Embedded.power, Ideal.top_pow]

theorem good_thick_of {t g} (good : ∀ s ≤ t, ∀ n ≤ 1, ∀ (J : Ideal (X.prod Y).A) [(X.prod Y).O.Homog J],
    J = ((⨆ i, e.diag i) ^ n * e.power s).map (cross p).ring → ((X.prod Y).O.sub J).Good g) (J : Ideal (X.prod Y).A) [(X.prod Y).Homog J]
    (q : J = (e.thick t).map (cross p).ring) : ((X.prod Y).O.sub J).Good g ∧ ((X.prod Y).O.quot J).Good g := by
  have top : (X.prod Y).O.Good g := (Mod.good_congr ((X.prod Y).O.incl ⊤) Submodule.topEquiv.bijective).1 <|
    good 0 zero_le 0 zero_le ⊤ (by rw [pow_zero, one_mul, power_zero, Ideal.map_top])
  have sub : ((X.prod Y).O.sub J).Good g := by
    refine good_upper (E := (X.prod Y).O) (P := fun s => (e.power s).map (cross p).ring) (N := fun s => ((⨆ i, e.diag i) * e.power s).map (cross p).ring)
      (fun _ => inferInstance) (fun _ => inferInstance) top (top_unique (le_iSup_of_le 0 (by rw [power_zero, Ideal.map_top]))) (fun s => ?_)
      (fun s d x h a b => exists_mul_mem_layer p h a fun _ _ _ T _ m _ => (T.kills_thick m).along p ?_)
      (Fintype.piFinset fun i => range (t i)) (fun a b l m => by simp at m ⊢; exact fun i => (l i).trans_lt (m i))
      (fun s m => good s (fun i => (mem_range.1 (Fintype.mem_piFinset.1 m i)).le) 1 le_rfl _ (by rw [pow_one])) J (by simp only [q, thick_eq, Ideal.map_iSup])
    · refine le_inf (Ideal.map_mono (Ideal.mul_le_inf.trans inf_le_right)) ?_
      rw [Ideal.iSup_mul, Ideal.map_iSup]
      exact iSup_le fun i => le_iSup₂_of_le (s + Pi.single i 1) (lt_add_of_pos_right s (by simp)) (by rw [power_succ])
    · exact SetLike.le_def.1 (iSup₂_le fun r n => Ideal.map_mono (power_le_thick n)) b
  exact ⟨sub, Mod.good₃ (f := (X.prod Y).O.incl J) (g := (X.prod Y).O.toQuot J) Subtype.val_injective (LinearMap.exact_subtype_mkQ J) (Submodule.mkQ_surjective J) sub top⟩

theorem exists_good_thick [e' : Embedded Y T] (pos : ∀ g ∈ e.cone, p.deg g ∈ e'.cone) : ∃ c c', ∀ t g h, g - e.unit c - e.unit t ∈ e.cone →
    h - e'.unit c' - p.deg (e.unit t) ∈ e'.cone → ∀ (J : Ideal (X.prod Y).A) [(X.prod Y).Homog J], J = (e.thick t).map (cross p).ring →
    ((X.prod Y).O.sub J).Good (g, h) ∧ ((X.prod Y).O.quot J).Good (g, h) := by
  have := base.noetherian
  let ε := Embedded.prod (e := e) (e' := e')
  let w : (S.ι → ℕ) →+ (X.prod Y).G := e.unitHom.prod (p.deg.comp e.unitHom)
  have hw {s t} (l : s ≤ t) : w t - w s ∈ ε.cone := e.mem_cone_prod.2 ⟨e.sub_mem_cone l, by simpa using! pos _ (e.sub_mem_cone l)⟩
  have low (i) (J : Ideal _) (v) (l : e.diag i ≤ J) (l' : Pi.single i 1 ≤ v) :
      (e.diag i).map (cross p).ring ≤ .span {f | f ∈ J.map (cross p).ring ∧ ∃ r, f ∈ (X.prod Y).deg (w v - ε.unit r)} :=
    Ideal.map_le_iff_le_comap.2 <| Ideal.span_le.2 <| Set.range_subset_iff.2 fun j => Ideal.subset_span ⟨Ideal.mem_map_of_mem _ (l (minor_mem_diag e i _ _)),
      (ε.mem_cone.1 (hw l')).imp fun r q => (X.prod Y).O.mem_of_eq ((cross p).map_mem (e.minor_mem i j.1 j.2)) (by rw [q, sub_sub_cancel, cross_deg, ← e.unit_single]; rfl)⟩
  obtain ⟨c, rees⟩ := exists_goodFrom_prod (X.prod Y).O (fun o : Option S.ι => (o.elim (⨆ i, e.diag i) e.diag).map (cross p).ring)
    (fun o => w (o.elim 1 (Pi.single · 1))) fun
      | some i => low i _ _ le_rfl le_rfl
      | none => (Ideal.map_iSup ..).trans_le (iSup_le fun i => low i _ _ (le_iSup _ i) fun l => by by_cases h : l = i <;> simp [h])
  obtain ⟨c', hc⟩ := ε.mem_cone.1 (add_mem (ε.unit_mem_cone c) (hw (zero_le (a := 1))))
  refine ⟨c' ∘ .inl, c' ∘ .inr, fun t g h hg hh => ?_⟩
  let G (I : Ideal (X.prod X).A) := ∀ (J : Ideal (X.prod Y).A) [(X.prod Y).O.Homog J], J = I.map (cross p).ring → ((X.prod Y).O.sub J).Good (g, h)
  have good (s) (l : s ≤ t) (n : ℕ) (l' : n ≤ 1) : G ((⨆ i, e.diag i) ^ n * e.power s) := fun J _ q => by
    refine (rees (·.elim n s) J (q.trans ?_)).at ?_
    · simp only [smul_eq_mul, Ideal.mul_top, Fintype.prod_option, ← Ideal.mapHom_apply, Embedded.power, map_mul, map_prod, map_pow]; rfl
    have : ∑ o : Option S.ι, o.elim n s • o.elim 1 (Pi.single · 1) = n • 1 + s := by ext; simp [Pi.single_apply]
    simp only [← map_nsmul, ← map_sum, this]
    convert add_mem (e.mem_cone_prod (g := (g, h) - ε.unit c' - w t) |>.2 ⟨hg, hh⟩) (hw (add_le_add (show n • 1 ≤ 1 from fun _ => by simpa) l)) using 1
    rw [hc, w.map_add 1, map_zero]; abel
  exact good_thick_of p good

end GaussianVarieties.Jets

import Gln.GaussianModel.Varieties.CycleClasses.KoszulDefect
import Gln.GaussianModel.Varieties.Jets.Main
import Gln.GaussianModel.Cohomology.Classes.LineBundles.VectorBundleAction

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace GaussianVarieties.Class
open GaussianCohomology RamanujanBound RamanujanBound.Variety Function CategoryTheory Jets Finset TensorProduct
open Fintype (card)

variable {k R σ ι κ μ : Type} [Field k] [Ring R] [Algebra k R] {X Y : Variety k} {A B C : X.Rep R} (M : X.Rep R) {a b g : X.G}
  [Fintype ι] [Fintype κ] [Fintype μ] {x : X.System σ} {tw : ℕ → ℤ} (L : Cx x.scale tw) {c p : ℕ}

abbrev copies (ι : Type) [Fintype ι] (a : X.G) : X.Rep R := .pi fun _ : ι => M.twist a

def mulMat (M : Type) [AddCommGroup M] [Module X.A M] (f : Matrix ι κ X.A) : (ι → M) →ₗ[X.A] κ → M := .pi fun j => ∑ i, f i j • .proj i

omit [Fintype κ] in
theorem mulMat_apply {M : Type} [AddCommGroup M] [Module X.A M] (f : Matrix ι κ X.A) (m j) : mulMat M f m j = ∑ i, f i j • m i := by simp [mulMat]

omit [Fintype μ] in
theorem mulMat_mul {M : Type} [AddCommGroup M] [Module X.A M] (f : Matrix ι κ X.A) (h : Matrix κ μ X.A) (m) : mulMat M h (mulMat M f m) = mulMat M (f * h) m := by
  ext j
  simp only [mulMat_apply, Matrix.mul_apply, smul_sum, sum_smul, smul_smul, mul_comm]
  exact sum_comm

omit [Fintype κ] in
theorem mulMat_comp {M N : Type} [AddCommGroup M] [Module X.A M] [AddCommGroup N] [Module X.A N] (f : Matrix ι κ X.A) (u : M →ₗ[X.A] N) (m) :
    mulMat N f (u ∘ m) = u ∘ mulMat M f m := by ext; simp [mulMat_apply]

def mat (f : Matrix ι κ X.A) (h : ∀ i j, f i j ∈ X.deg (b - a)) : copies M ι a ⟶ copies M κ b :=
  ⟨⟨mulMat M f, fun {g m} l => Mod.mem_pi.2 fun j => show mulMat M f m j ∈ M.deg (g + b) by
    rw [mulMat_apply]; exact Submodule.sum_mem _ fun i _ => M.smul_mem' (h i j) (Mod.mem_pi.1 l i) (by abel)⟩, fun r => mulMat_comp f (M.act r)⟩

abbrev term (p : ℕ) : X.Rep R := copies M (L.V p) (tw p • x.deg)

def step (p : ℕ) : term M L (p + 1) ⟶ term M L p := mat M (L.d p) fun i j => sub_smul (tw p) _ x.deg ▸ L.maps p i j

theorem step_step (m) : step M L p (step M L (p + 1) m) = 0 := (mulMat_mul (M := M) _ _ m).trans (funext <| by simp [L.d_d, mulMat_apply]; exact fun _ => rfl)

abbrev syz (p : ℕ) : X.Rep R := Rep.coker (step M L p)

def toTerm (p : ℕ) : syz M L (p + 1) ⟶ term M L p := Variety.Rep.desc (step M L p) fun _ ⟨m, e⟩ => e ▸ step_step M L m

def termMap (u : A ⟶ B) (p : ℕ) : term A L p ⟶ term B L p := Rep.piLift fun i => Rep.piProj _ i ≫ Rep.twistMap u _

theorem step_termMap (u : A ⟶ B) (m) : step B L p (termMap L u _ m) = termMap L u _ (step A L p m) := mulMat_comp _ u.hom m

def syzygyMap (u : A ⟶ B) (p : ℕ) : syz A L p ⟶ syz B L p :=
  Variety.Rep.desc (termMap L u p ≫ Rep.toCoker _) fun _ ⟨m, e⟩ => e ▸ (Submodule.Quotient.mk_eq_zero _).2 ⟨_, step_termMap L u m⟩

theorem termMap_exact {u : A ⟶ B} {v : B ⟶ C} (e : Exact u.hom v.hom) (s : Surjective v.hom) (p) :
    Exact (termMap L u p).hom (termMap L v p).hom ∧ Surjective (termMap L v p).hom :=
  ⟨fun m => funext_iff.trans ((forall_congr' fun i => e (m i)).trans (Classical.skolem.trans (exists_congr fun _ => funext_iff.symm))), s.comp_left⟩

theorem syzygyMap_exact {u : A ⟶ B} {v : B ⟶ C} (e : Exact u.hom v.hom) (s : Surjective v.hom) (p) :
    Exact (syzygyMap L u p).hom (syzygyMap L v p).hom ∧ Surjective (syzygyMap L v p).hom := by
  have k := termMap_exact L e s
  refine ⟨(Submodule.mkQ_surjective _).forall.2 fun m => ⟨fun z => ?_, ?_⟩, .of_comp (g := Submodule.mkQ _) ((Submodule.mkQ_surjective _).comp (k p).2)⟩
  · obtain ⟨n, z⟩ := (Submodule.Quotient.mk_eq_zero _).1 z
    obtain ⟨n, rfl⟩ := (k _).2 n
    obtain ⟨a, h⟩ := ((k p).1 (m - step B L p n)).1 ((map_sub ..).trans (sub_eq_zero.2 (z.symm.trans (step_termMap L v n))))
    exact ⟨Submodule.mkQ _ a, (Submodule.Quotient.eq _).2 ⟨-n, (map_neg ..).trans ((sub_sub_cancel_left ..).symm.trans (congrArg (· - m) h.symm))⟩⟩
  · rintro ⟨⟨a⟩, h⟩
    rw [← h]
    exact congrArg (Submodule.mkQ _) ((k p).1.apply_apply_eq_zero a)

variable {L}

theorem exists_homotopy (s : ∀ n, L.Split c n) (p j) : ∃ (h : term M L p ⟶ (term M L (p + 1)).twist (c • x.deg))
    (h' : term M L (p + 1) ⟶ (term M L (p + 2)).twist (c • x.deg)), ∀ m, (show term M L (p + 1) from h (step M L p m)) + step M L (p + 1) (h' m) = x.val j ^ c • m := by
  obtain ⟨h, d, e⟩ := s (p + 1) j
  let H (p) : term M L p ⟶ (term M L (p + 1)).twist (c • x.deg) :=
    mat M (b := c • x.deg + tw (p + 1) • x.deg) (h p) (fun i j => by convert (show h p i j ∈ X.deg _ from d p i j) using 2; module) ≫
      ⟨⟨.id, fun l => Mod.mem_pi.2 fun i => show _ ∈ M.deg _ by rw [add_assoc]; exact Mod.mem_pi.1 l i⟩, fun _ _ => rfl⟩
  refine ⟨H p, H _, fun (m : _ → M) => show mulMat M _ (mulMat M _ m) + mulMat M _ (mulMat M _ m) = x.val j ^ c • m from funext fun i => ?_⟩
  simp only [mulMat_mul, Pi.add_apply, mulMat_apply, ← sum_add_distrib, ← add_smul, ← Matrix.add_apply, e p p.lt_succ_self]
  simp [Scale.pow, Matrix.diagonal_apply]

theorem shortExact_toTerm_toCoker (s : ∀ n, L.Split c n) (p) : X.ShortExact (toTerm M L p).mod.hom (Rep.toCoker (step M L p)).mod.hom := by
  refine ⟨fun m z => mem_torsion_iff_radical.2 (x.irr_le.trans (Ideal.radical_le_radical_iff.2 (Ideal.span_le.2 (Set.range_subset_iff.2 fun j => ⟨c, ?_⟩)))),
    fun m => ?_, fun n z a _ => ?_, fun n a _ => ⟨0, by simpa using Submodule.mkQ_surjective _ n⟩⟩
  · obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ m
    obtain ⟨h, h', e⟩ := exists_homotopy M s p j
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨h' m, show _ = x.val j ^ c • m by rw [← e m, show step M L p m = 0 from z, map_zero]; exact (zero_add _).symm⟩
  · obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ m
    exact Set.mem_of_eq_of_mem ((Submodule.Quotient.mk_eq_zero _).2 ⟨m, rfl⟩) (X.torsion _).zero_mem
  · obtain ⟨m, e⟩ := (Submodule.Quotient.mk_eq_zero _).1 z
    exact ⟨0, Submodule.mkQ _ m, by rw [pow_zero, one_smul]; exact e⟩

theorem syzygy_zero_like_tensor {V : X.Mod} {v} (h : L.Presents V v) : (syz M L 0).Like (M.tensor V) := by
  let i (p) := piScalarRight X.A X.A M (L.V p)
  let q : (L.V 0 → M) →ₗ[X.A] M ⊗[X.A] V := ∑ j, (TensorProduct.mk X.A M V).flip (v j) ∘ₗ .proj j
  have hq (m) : q m = ∑ j, m j ⊗ₜ v j := by simp [q]
  have a : mulMat M (L.d 0) ∘ₗ (i 1).1 = (i 0).1 ∘ₗ (L.d 0).vecMulLinear.lTensor M := ext' fun m r => funext fun j => by
    simp [i, mulMat_apply, Matrix.vecMul, dotProduct, sum_smul, smul_smul, mul_comm]
  have b : q ∘ₗ (i 0).1 = .id ∘ₗ (Fintype.linearCombination X.A v).lTensor M := ext' fun m r => by
    simp [i, hq, Fintype.linearCombination_apply, tmul_sum, smul_tmul']
  have z (m) : q (mulMat M (L.d 0) m) = 0 := by
    simp only [hq, mulMat_apply, sum_tmul, smul_tmul]
    rw [sum_comm]; simp only [← tmul_sum, h.zero, tmul_zero, sum_const_zero]
  have iso (p) : X.IsoOn .univ (i p).1 := .of_bijective (i p).bijective
  have one : X.IsoOn .univ (.id : M ⊗[X.A] V →ₗ[X.A] _) := .of_bijective bijective_id
  let Q : term M L 0 ⟶ M.tensor V := ⟨⟨q, fun {g m} l => hq m ▸ Submodule.sum_mem _ fun j _ => M.tmul_mem V (Mod.mem_pi.1 l j) (h.mem j) (by module)⟩,
    fun r m => (hq _).trans (((congrArg ((M.tensor V).act r) (hq m)).trans (map_sum ..)).symm)⟩
  have le : (mulMat M (L.d 0)).range ≤ q.ker := fun _ ⟨m, e⟩ => e ▸ z m
  exact Rep.like_of_isoOn (Variety.Rep.desc Q le) (isoOn_iff.2 ⟨(exactOn_iff_injOn le).1 ((exactOn_congr (isoOn_iff.1 (iso 1)).2 (iso 0) (isoOn_iff.1 one).1 a b).1
    (h.exact.lTensor M h.onto)), surjOn_iff.2 fun y t n => (surjOn_iff.1 ((surjOn_congr (isoOn_iff.1 (iso 0)).2 one b).1 (h.onto.lTensor M)) y t n).imp
      fun _ ⟨l, m, e⟩ => ⟨l, Submodule.mkQ _ m, e⟩⟩)

variable [Norm R] [Neumann R]

theorem dim_copies [Spaced M] : dim (copies M ι a) g = card ι * dim M (g + a) := by simp [dim_pi]

theorem lrank_step : linearMapRealRank ((step M L p).part g) = linearMapRealRank ((toTerm M L p).part g) := realModuleDim_congr <| .ofEq _ _ <|
  LinearMap.range_comp_of_range_eq_top ((toTerm M L p).part g) (LinearMap.range_eq_top.2 (Rep.part_surjective (u := Rep.toCoker _) (Submodule.mkQ_surjective _) g))

theorem dim_ker_toTerm [Spaced M] [Fintype σ] [LinearOrder σ] (s : ∀ n, L.Split c n) {ε : ℝ}
    (h : ∀ r ∈ [p + 1, p + 2], ∀ q : ℤ, |q| ≤ card σ * c → card (L.V r) * defect M x.form (g + (q + tw r) • x.deg) ≤ ε) :
    dim (Rep.ker (toTerm M L p)) g ≤ loss σ c * (2 * ε) := by
  have k (r m q l) := (defect_pow (ι := L.V r) (M.twist (tw r • x.deg)) x (g + q • x.deg)).trans (by simpa [add_smul, add_assoc] using h r m q l)
  have := exact_le x (step M L (p + 1)) (step M L p) (step_step M L) (exists_homotopy M s p) fun q l => add_le_add (k _ (by simp) q l) (k _ (by simp) q l)
  rw [lrank_step] at this
  rw [dim_ker, dim_coker]; linarith

variable [X.Projective] {M}

theorem fine_pi {L : ι → X.Rep R} (h : ∀ i, (L i).Fine g) : (Rep.pi L).Fine g := by
  classical
  exact Rep.pi_induction L (fun _ E => E.Fine g) (fun _ n => Rep.fine_of_null n g) fun _ i _ _ _ s f => by apply s.fine₂ <;> first | exact f | exact h i

theorem isSheaf_syzygy (s : ∀ n, L.Split c n) (h : M.IsSheaf) (p) : (syz M L p).IsSheaf :=
  Rep.isSheaf_of_resolution (K := syz M L) (fun p => .of_shortExact _ _ (shortExact_toTerm_toCoker M s p)) (fun _ => .pi fun _ => h.twist _) p

theorem fine_syzygy (s : ∀ n, L.Split c n) (h : M.IsSheaf) (f : ∀ j < X.width, M.Fine (g + tw (p + j) • x.deg)) : (syz M L p).Fine g :=
  Rep.fine_of_resolution (K := fun j => syz M L (p + j)) (fun _ => .of_shortExact _ _ (shortExact_toTerm_toCoker M s _)) (fun _ => .pi fun _ => h.twist _)
    fun j l => fine_pi fun _ => Rep.fine_twist.2 (f j l)

theorem dimH_syzygy_le (s : ∀ n, L.Split c n) (h : M.IsSheaf) (f : ∀ j ≤ X.width, M.Fine (g + tw j • x.deg)) :
    (syz M L 0).dimH 0 g ≤ card (L.V 0) * M.dimH 0 (g + tw 0 • x.deg) := by
  have := congr(ClassSpace.chi (ClassSpace.twist g $((Rep.Short.of_shortExact _ _ (shortExact_toTerm_toCoker M s 0)).cl (isSheaf_syzygy s h _) (isSheaf_syzygy s h _))))
  rw [ClassSpace.cl_pi fun _ => h.twist _, map_add, map_add, map_sum, map_sum, ClassSpace.chi_twist_cl (isSheaf_syzygy s h _), ClassSpace.chi_twist_cl (isSheaf_syzygy s h _),
    ClassSpace.chi_twist_cl (h.twist _), Rep.chi_twist, (f 0 (by omega)).chi, (fine_syzygy s h fun j _ => f _ (by omega)).chi, (fine_syzygy s h fun j _ => f _ (by omega)).chi,
    sum_const, nsmul_eq_mul] at this
  exact (le_add_of_nonneg_left (Rep.dimH_nonneg ..)).trans this.ge

theorem good_syzygy (s : ∀ n, L.Split c n) (h : M.IsSheaf) (f : ∀ j ≤ p + 1 + X.width, M.Good (g + tw j • x.deg)) : (syz M L p).Good g := by
  have G (j l) : (term M L j).Good g := Mod.good_pi.2 fun _ => Mod.good_twist.2 (f j l)
  have Z (q) (l : q ≤ p + 2) := (fine_syzygy (p := q) s h fun j _ => h.fine (f _ (by omega)).higher).higher
  have onto (q) (l : q ≤ p + 1) (c) (m : c ∈ ((syz M L q).toMod.H 0).deg g) : ∃ n, X.toH (syz M L q) n = c := by
    have E := shortExact_toTerm_toCoker M s q
    obtain ⟨b, m', rfl⟩ := E.exists₃ m ((Z _ (by omega) 0).le (E.δ_mem m))
    obtain ⟨n, -, rfl⟩ := (G q (by omega)).exists m'
    exact ⟨Submodule.mkQ _ n, rfl⟩
  refine .of (fun m d t => ?_) (onto p (by omega)) (Z p (by omega))
  obtain ⟨⟨n, d'⟩, e⟩ := Rep.part_surjective (u := Rep.toCoker (step M L p)) (Submodule.mkQ_surjective _) g ⟨m, d⟩
  obtain rfl : Rep.toCoker (step M L p) n = m := congr(($e).val)
  obtain ⟨b, l, e⟩ := (shortExact_toTerm_toCoker M s p).exists₂ ((term M L p).toMod.toH.map_mem d') (toH_eq_zero.2 t)
  obtain ⟨⟨a, l'⟩, q⟩ := (Rep.mem_range_part (u := (syz M L (p + 1)).toH) (n := ⟨b, l⟩)).2 (onto _ le_rfl b l)
  obtain rfl : X.toH (syz M L (p + 1)) a = b := congr(($q).val)
  obtain rfl := (G p (by omega)).bijOn.injOn ((toTerm M L p).mod.map_mem l') d' e
  obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ a
  exact (Submodule.Quotient.mk_eq_zero _).2 ⟨a, rfl⟩

end GaussianVarieties.Class

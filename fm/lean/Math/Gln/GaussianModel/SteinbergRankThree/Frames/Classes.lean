import Gln.GaussianModel.SteinbergRankThree.Frobenius.Defs
import Gln.GaussianModel.SteinbergRankThree.Shimura.SpecialPoints.FixedPoints
import Gln.GaussianModel.SteinbergRankThree.Surface.Variety
import Gln.GaussianModel.SteinbergRankThree.Surface.Variety.CongruenceLevels
noncomputable section
namespace SteinbergRankThree.Model
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Hodge

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} (𝓜 : Model W σ)

instance pointed : 𝓜.v.Pointed := ⟨(𝓜.dense (Classical.arbitrary Special).point).mono fun _ ⟨g, e⟩ => e ▸ (𝓜.rational _).smul g⟩

def toMap (φ : W.pairs) : 𝓜.v.Map 𝓜.v (scaling φ.1) where
  emb := (𝓜.act φ).toPartialFieldEmb _
  bound_le := le_rfl
  const c := (congrArg _ (𝓜.sym_emb φ c)).mp ((𝓜.sym φ).const c)
  frame m := ⟨_, (𝓜.sym φ).mem m, (𝓜.sym φ).width_eq m, 𝓜.act_K φ (𝓜.v.subset m)⟩

theorem hasLevel_pad {T ψ N n} (m : T ∈ 𝓜.v.frames) (f : (G.toLevel N n).Fixes ψ) : 𝓜.HasLevel (𝓜.v.pad T ψ) := ⟨N, n, fun g l _ e =>
  (𝓜.act_translate (g := G.toGt g) e _).trans (𝓜.v.act_of_mem (G.mem_toLevel.2 ⟨g, l, rfl⟩) (Sys.kernel_mem_sys.2 (𝓜.v.fieldAt_K m f)))⟩

theorem frequently_hasLevel {η} (p : 0 < η) : ∃ᶠ p in 𝓜.v.variety.pads η, 𝓜.HasLevel p.1 := fun h =>
  let ⟨T, m, w⟩ := 𝓜.v.exists_frame p
  G.frequently_fixes (Level.thin_bot (G := 𝔾) ▸ (𝓜.v.tower.eventually_pads.1 h T m w).mono fun _ h ⟨_, _, f⟩ => h (𝓜.hasLevel_pad m f))

theorem _root_.SteinbergRankThree.Frobenius.exists_conj_level (h : Addrˣ) {n : ℕ} (n0 : n ≠ 0) : ∃ m ≠ 0, ∀ g ∈ level m, h * g * h⁻¹ ∈ level n := by
  have o : {g : Addrˣ | (h * g * h⁻¹).1 - 1 ∈ Addr.multiples n} ∈ 𝓝 1 :=
    ((Addr.isOpen_multiples n0).preimage (by fun_prop)).mem_nhds (by simp)
  obtain ⟨m, m0, s⟩ := exists_level_subset o
  have k (g) (l : g ∈ level m) : (h * g * h⁻¹).1 - 1 ∈ Addr.lattice n := by
    refine ⟨Addr.mem_finite.2 ?_, s l⟩
    rw [show (h * g * h⁻¹).1 - 1 = h.1 * (g.1 - 1) * h⁻¹.1 by simp [mul_sub, sub_mul], ← smul_mul_assoc, ← mul_smul_comm, Addr.mem_finite.1 l.1.1]
    simp
  exact ⟨m, m0, fun g l => ⟨k g l, by simpa [mul_assoc] using k g⁻¹ (inv_mem l)⟩⟩

def Good (X : Sys 𝓜.Fn) : Prop := ∃ s : 𝓜.v.Stage, (∃ N n, G.toLevel N n ≤ s.level) ∧ s.variety.Finite X

theorem _root_.SteinbergRankThree.G.toLevel_anti {N M n m} (d : N ∣ M) : G.toLevel M m ≤ G.toLevel N n := fun _ k =>
  G.mem_toLevel.2 ((G.mem_toLevel.1 k).imp fun _ h => ⟨level_le d h.1, h.2⟩)

theorem exists_stage {N : ℕ} (n : N ≠ 0) : ∃ (s : 𝓜.v.Stage) (M : ℕ) (m : M ≠ 0), s.level = G.toLevel M m ∧ N ∣ M := by
  obtain ⟨M, m, h⟩ := G.exists_toLevel 𝓜.S.nhd_mem
  exact ⟨𝓜.v.stage (G.toLevel _ (mul_ne_zero n m)) (nhdsSet_mono (SetLike.coe_subset_coe.2 (G.toLevel_anti (dvd_mul_left M N))) h), N * M, mul_ne_zero n m, rfl, dvd_mul_right ..⟩

@[reducible] def classes : 𝓜.Classes where
  V := 𝓜.v.variety
  const_eq := 𝓜.const_eq
  field_eq := 𝓜.field_eq
  act φ := (𝓜.toMap φ).towerHom.cl
  dot_act φ a b := by simp
  finite φ := (𝓜.toMap φ).towerHom.finite
  act_cls φ := (𝓜.toMap φ).towerHom.cl_cls
  H := 𝓜.v.H
  timelike := 𝓜.v.tower.timelike_H
  act_H φ := (𝓜.toMap φ).cl_H _
  Good := 𝓜.Good
  good_move φ := fun ⟨s, ⟨N, n, l⟩, x⟩ => by
    obtain ⟨N', n', c⟩ := Frobenius.exists_conj_level φ.1.2 n
    obtain ⟨s', M, m, e, d⟩ := 𝓜.exists_stage n'
    refine ⟨s', ⟨M, m, e.ge⟩, (𝓜.toMap φ).finite (fun u k => l ?_) x⟩
    obtain ⟨g, j, rfl⟩ := G.mem_toLevel.1 (e.le k)
    exact G.mem_toLevel.2 ⟨G.conj φ.1.2 g, c g (level_le d j), Subtype.ext (by simp [G.conj, Gt.conj, G.toGt]; rfl)⟩
  nef := by
    obtain ⟨s, M, m, e, -⟩ := 𝓜.exists_stage one_ne_zero
    have l : 𝓜.v.tower.level ≤ s.level := bot_le
    refine (Surface.Var.Stage.incl_H l).subst (motive := (· ∈ _)) (map_mem_closure (Surface.Var.Stage.incl l).cl.continuous s.nef_H ?_)
    rintro _ ⟨X, t, p, rfl⟩
    by_cases x : s.variety.Finite X
    · exact ⟨X, ⟨s, ⟨M, m, e.ge⟩, x⟩, t, p, by rw [map_smul, Surface.Var.Stage.incl_cls l x]⟩
    · exact ⟨1, ⟨s, ⟨M, m, e.ge⟩, .one⟩, 0, le_rfl, by simp [Variety.cls_of_not x]⟩
  stage {ι} _ X h := by
    have := Fintype.ofFinite ι
    choose s l x using h
    choose N n l using l
    obtain ⟨s', M, m, e, d⟩ := 𝓜.exists_stage (Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) => n i)
    have b : 𝓜.v.tower.level ≤ s'.level := bot_le
    refine ⟨s'.variety, (Surface.Var.Stage.incl b).cl, rfl, by simp, fun i => Surface.Var.Stage.finite_of_le (e.trans_le (le_trans ?_ (l i))) (x i), M, m,
      fun Y y => ⟨⟨s', ⟨M, m, e.ge⟩, y⟩, Surface.Var.Stage.finite_of_le b y, Surface.Var.Stage.incl_cls b y, fun g k φ q => ?_⟩⟩
    · exact G.toLevel_anti ((Finset.dvd_prod_of_mem N (Finset.mem_univ i)).trans d)
    · exact (𝓜.act_translate (g := G.toGt g) q _).trans (𝓜.v.act_of_mem (e.ge (G.mem_toLevel.2 ⟨g, k, rfl⟩)) (s'.field_eq.le y.over.kernel))

end SteinbergRankThree.Model

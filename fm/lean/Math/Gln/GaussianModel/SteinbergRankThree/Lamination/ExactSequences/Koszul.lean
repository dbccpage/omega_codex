import Gln.GaussianModel.SteinbergRankThree.Lamination.ExactSequences.LocalKoszul
import Gln.GaussianModel.SteinbergRankThree.Lamination.ExactSequences.Solvability
import Gln.GaussianModel.SteinbergRankThree.Lamination.ExactSequences.RegularModules.Basic

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half Filter Topology MeasureTheory MulOpposite
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Γ H κ κ' : Type} [Leaf P] [TopologicalSpace H]
  [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H] [IsLamination P Γ H] {p : Polarisation P Γ} {j : Cocycle σ P Γ}
  {ρ : σ → H → P → ℝ≥0} {τ : κ → σ → H → P → ℝ≥0}

theorem Peaks.koszul (N : Peaks P H) (L : Label K P Γ H) (h : IsWide p.ω ρ) {j : ℝ → Cocycle σ P Γ}
    (k : ∀ v, (j v).Keeps fun i g z => ρ i g z * N.ω g z ^ expo v i)
    (mem : ∀ v w, ∀ s ∈ L.sections (j v), 0 ≤ v → 0 < w → ∀ c, N.scalar L.toCuts w c s ∈ L.sections (j (v + w)))
    {w : Fin N.m → ℝ} (pos : ∀ c, 0 < w c) {f : Finset (Fin N.m) → L.Fun}
    (m : ∀ S, f S ∈ L.sections (j (∑ c ∈ S, w c)) ∧ L.Le (f S) fun i g z => ρ i g z * N.ω g z ^ expo (∑ c ∈ S, w c) i)
    (e : kos (fun c => N.scalar L.toCuts (w c) c) f = 0) : ∃ x : Finset (Fin N.m) → L.Fun,
      (∀ S, x S ∈ L.sections (j (∑ c ∈ S, w c)) ∧ L.Le (x S) fun i g z => ρ i g z * N.ω g z ^ expo (∑ c ∈ S, w c) i) ∧
        kos (fun c => N.scalar L.toCuts (w c) c) x = f := by
  lamination_instances P Γ H
  have nn (S : Finset (Fin N.m)) : 0 ≤ ∑ c ∈ S, w c := Finset.sum_nonneg fun c _ => (pos c).le
  have sum (S : Finset (Fin N.m)) := scaledExponent_sum (σ := σ) (S := S) fun c _ => (pos c).le
  have wd (S : Finset (Fin N.m)) := h.mul_right (N.isNef.power (.expo (∑ c ∈ S, w c)))
  let A := kosMap fun c => N.scalar L.toCuts (w c) c
  refine L.solve A (M := A.ker ⊓ .pi .univ fun S => L.sections (j (∑ c ∈ S, w c))) wd wd (fun _ => k _) (fun _ => k _)
    (continuous_pi fun S => continuous_finsetSum _ fun c _ => (continuous_zsmul _).comp
      (((N.isScalar (pos c) c).continuous (L := L.toCuts)).comp (continuous_apply (S.erase c))))
    (fun s m S => m.2 S trivial) (fun x m => ⟨kos_kos (fun a b => (N.isScalar (pos a) a).commute (N.isScalar (pos b) b)) x, fun S _ => kos_mem fun c u => ?_⟩)
    (fun μ u x l S => Cuts.Le.sum fun c m => Cuts.Le.sign ?_ _) ?_ f ⟨e, fun S _ => (m S).1⟩ fun S => (m S).2
  · dsimp only; rw [← Finset.sum_erase_add S w u]; exact mem _ _ _ (m _) (nn _) (pos c) c
  · refine (N.isScalar (pos c) c).le ((wd _).1.mul u) ((wd _).1.mul u) (fun a _ => (scaledExponent_add (nn (S.erase c)) (pos c).le).mono fun i e g v z _ => ?_) (l _)
    dsimp only [Pi.mul_apply]; grw [nnnorm_pow, N.le v.1, ← Finset.sum_erase_add S w m, e]; exact le_of_eq (by ring)
  filter_upwards [h.shade (Γ := Γ) p.ample, eventually_all.2 fun c => Ioo_mem_nhdsGT (pos c)] with ε n le μ sh R s m l
  obtain ⟨x, a, b⟩ := N.koszul_near L.toCuts (n μ sh).1 pos (fun c => (le c).2.le) R
    (fun S => (l S).mono fun _ => (sum S).mono fun i e _ _ _ _ => by rw [e, mul_right_comm]) m.1
  refine ⟨x, fun S => (a S).mono fun _ => (sum S).mono fun i e _ _ _ _ => by rw [e, mul_right_comm],
    fun S => (b S).mono fun _ => (sum S).mono fun i e g _ z _ => ?_⟩
  grw [e, ← sh.mul_dip_one_le_dip]; exact le_of_eq (by ring)

namespace Net

variable (N : Net P Γ H) (L : Label K P Γ H)

theorem koszul (h : IsWide p.ω ρ) (k : j.Keeps ρ) {w : Fin N.m → ℝ} (pos : ∀ c, 0 < w c) {f : Finset (Fin N.m) → L.Fun}
    (m : ∀ S, f S ∈ L.sections (j * N.cocycle (∑ c ∈ S, w c)) ∧ L.Le (f S) (ρ * N.weight (∑ c ∈ S, w c)))
    (e : kos (fun c => N.scalar L.toCuts (w c) c) f = 0) : ∃ g : Finset (Fin N.m) → L.Fun,
      (∀ S, g S ∈ L.sections (j * N.cocycle (∑ c ∈ S, w c)) ∧ L.Le (g S) (ρ * N.weight (∑ c ∈ S, w c))) ∧
        kos (fun c => N.scalar L.toCuts (w c) c) g = f := by
  exact N.peaks.koszul L h (fun v => k.mul (N.keeps_weight v)) (fun _ _ _ => N.scalar_mem_add L) pos m e

theorem regular (h : IsWide p.ω ρ) (k : j.Keeps ρ) : (N.scalars L.toCuts).Regular fun v => L.T (j * N.cocycle v) (ρ * N.weight v) := by
  lamination_instances P Γ H
  refine ⟨N.graded L h.1, fun v a w b f m e => ?_⟩
  have nn (S : Finset (Fin N.m)) : 0 ≤ S.card * w := by positivity
  have mem {v s} := L.mem_T (j := j * N.cocycle v) (s := s) (h.1.mul (N.isNef v).1)
  choose m t l using fun S => mem.1 (m S)
  obtain ⟨T, le⟩ := Finite.exists_le t
  have sec (S : Finset (Fin N.m)) : L.sections (j * N.cocycle v * N.cocycle (∑ _c ∈ S, w)) = L.sections (j * N.cocycle (v + S.card * w)) := by
    simp [L.sections_congr ((Cocycle.Same.refl j).mul (N.cocycle_add a (nn S))), mul_assoc]
  obtain ⟨g, u, eq⟩ := N.koszul L (h.mul_right (N.isNef v)) (k.mul (N.keeps_weight v)) (fun _ => b) (f := op (dilate K (-T)) • f)
    (fun S => ⟨Submodule.smul_mem _ _ (sec S ▸ m S), (Cuts.le_dilate.2 (l S)).mono fun _ => (N.weight_add a (nn S)).mono fun i e _ _ _ _ => by
      grw [le S]; simp [size_neg, e, mul_assoc]⟩) (by rw [kos_smul, show kos _ f = 0 from e, smul_zero])
  refine ⟨op (dilate K T) • g, fun S => Submodule.smul_mem _ _ (mem.2 ⟨sec S ▸ (u S).1, 0, ?_⟩), ?_⟩
  · exact (u S).2.mono fun _ => (N.weight_add a (nn S)).mono fun i e _ _ _ _ => by simp [e, mul_assoc]
  · rw [kos_smul, show kos _ g = _ from eq, smul_smul, ← op_mul, ← dilate_add]; simp

end Net

end SteinbergRankThree.Lam

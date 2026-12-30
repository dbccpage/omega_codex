import Gln.GaussianModel.SteinbergRankThree.Separation.Orbit.Defs
import Gln.GaussianModel.SteinbergRankThree.Separation.Contacts.RegularValues

noncomputable section
namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω L : Lin} [Tensor Ω] [Complete Ω] [Tensor L] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} {H : Set G}

variable (v) in
structure Probe where
  ι : Type
  [finite : Finite ι]
  T : ι → Frame Ω G P
  ψ : ι → Profile G
  X : Ω.Sub (ι × Unit)
  mem (i) : T i ∈ v.frames
  fits (i) : S.Fits (T i) (ψ i)
  const : v.const X

attribute [instance] Probe.finite

def Probe.result (t : v.Probe) (j : PartialFieldEmb v.const L) (z : Ω.Sub Unit → L.Sub Unit) (g : G) : ℝ :=
  rk (Lin.Sub.pi (fun i => z ((t.T i).K (g • v.pt) (t.ψ i))) ⊓ j t.X)

def Probe.least (t : v.Probe) : ℝ := rk (Frame.block t.T t.ψ v.pt ⊓ t.X)

private theorem rk_sum {J : Type} [Fintype J] {ι : J → Type} [∀ a, Finite (ι a)] (A : (Σ a, ι a) → L.Sub Unit) (X : ∀ a, L.Sub (ι a × Unit)) :
    rk (Lin.Sub.pi A ⊓ (Lin.Sub.sigma X).reindex (Equiv.sigmaProdDistrib ..).symm) = ∑ a, rk (Lin.Sub.pi (A ⟨a, ·⟩) ⊓ X a) := by
  rw [← rk_sigma, ← rk_reindex (Equiv.sigmaProdDistrib ..).symm]; congr 1; ext; simp [Sigma.forall, forall_and, Equiv.sigmaProdDistrib]

variable [Complete L] (h : v.DenseOrbits H) {j : PartialFieldEmb v.const L}
include h

theorem DenseOrbits.exists_filter {z} (a : v.IsValue z) (c : ∀ X, v.const X → z X = j X) (low : ∀ (t : v.Probe) (g), t.least ≤ t.result j z g) :
    ∃ l : Filter G, l.NeBot ∧ H ∈ l ∧ ∀ t : v.Probe, Tendsto (t.result j z) l (𝓝 t.least) := by
  classical
  have k (s : Finset v.Probe × ℕ) : ∃ g ∈ H, ∀ t ∈ s.1, t.result j z g - t.least < 1 / (s.2 + 1) := by
    let t i := (s.1.equivFin.symm i).1
    have m := v.const.toClass.sigma fun i => (t i).const
    obtain ⟨g, n, l⟩ := h L j z a c (Σ i, (t i).ι) (fun p => (t p.1).T p.2) (fun p => (t p.1).ψ p.2) _ (fun p => (t _).mem _) (fun p => (t _).fits _)
      (v.const.toClass.reindex (e := (Equiv.sigmaProdDistrib ..).symm) m) (1 / (s.2 + 1)) Nat.one_div_pos_of_nat
    rw [← j.toPPoint_apply, j.toPPoint.map_reindex _ m, j.toPPoint.map_sigma fun i => (t i).const, Frame.block, rk_sum, rk_sum, ← sub_lt_iff_lt_add',
      ← Finset.sum_sub_distrib] at l
    refine ⟨g, n, fun u k => ?_⟩
    simpa only [t, Equiv.symm_apply_apply] using
      (Finset.single_le_sum (fun i _ => sub_nonneg.2 (low (t i) g)) (Finset.mem_univ (s.1.equivFin ⟨u, k⟩))).trans_lt l
  choose g m k using k
  refine ⟨(atTop ×ˢ atTop).map g, inferInstance, Filter.mem_map.2 (univ_mem' m), fun t => tendsto_map' (tendsto_sub_nhds_zero_iff.1 ?_)⟩
  exact squeeze_zero' (.of_forall fun _ => sub_nonneg.2 (low ..)) (((eventually_ge_atTop {t}).prod_inl _).mono fun s n => (k s t (by simpa using n)).le)
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp tendsto_snd)

theorem DenseOrbits.becomeGeneric [IsRich Ω] {x : Maass.PPoint v.field L} (e : x.Extends j) : ∃ l : Filter G, l.NeBot ∧ H ∈ l ∧
    ∀ ⦃ι : Type⦄ [Finite ι] ⦃X Y : Ω.Sub ι⦄, v.field X → v.field Y → Tendsto (fun g => rk (x (v.act g X) ⊓ x (v.act g Y))) l (𝓝 (rk (X ⊓ Y))) := by
  let y g : Maass.PPoint v.field L := x.comp (v.act g).toPPoint fun _ _ _ => v.act.mem g
  have c g : (y g).Extends j := ⟨v.const_le, fun {_ _ X} c => (congrArg (fun X => x X) (v.act_const g c)).trans (e.2 c)⟩
  have k g {T} (m : T ∈ v.frames) ψ : x (T.K (g • v.pt) ψ) = y g (T.K v.pt ψ) := congrArg (fun X => x X) (v.act_K g m ψ).symm
  have r (t : v.Probe) : t.result j (fun X => x X) = fun g => rk (y g (Frame.block t.T t.ψ v.pt) ⊓ j t.X) := funext fun g => by
    rw [Frame.block, (y g).map_pi fun i => v.field_K (t.mem i) _]; simp only [Probe.result, k g (t.mem _)]
  obtain ⟨l, n, m, t⟩ := h.exists_filter x.isValue (fun _ c => e.2 c) fun t g => by
    simpa only [r, ← (c g).2 t.const, Probe.least] using (y g).le_rk_inf (v.field_block t.mem t.ψ) (v.const_le t.const)
  refine ⟨l, n, m, TendsToType.becomeGeneric (x := y) (fun α _ p q X o => ?_) c (v.field_eq_tiny univ_mem 0)⟩
  have b {N : Lin} [Tensor N] (A : v.Tiny .univ 0 → N.Sub Unit) X :
      rk (blockOf A p q ⊓ X) = rk (Lin.Sub.pi (fun a => perm (p a) (A (q a))) ⊓ X.reindex (Equiv.sigmaEquivProd ..)) := by
    rw [← rk_reindex (Equiv.sigmaEquivProd ..)]; congr 1; ext; simp [blockOf]
  have f a := v.move_mem (q a).mem (p a)
  specialize t ⟨α, _, _, _, f, fun a => (q a).fits.move (p a), v.const.toClass.reindex (e := Equiv.sigmaEquivProd ..) o⟩
  simp only [b]
  refine t.congr fun g => ?_
  simp only [r, Frame.block]
  rw [(y g).map_pi fun a => v.field_K (f a) _, ← j.toPPoint_apply, j.toPPoint.map_reindex _ o]
  simp only [Frame.move_K, (y g).map_perm _ (v.field_K (q _).mem _), j.toPPoint_apply]

end SteinbergRankThree.Surface.Var

import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Main
import Gln.GaussianModel.SteinbergRankThree.Lamination.ExactSequences.RegularModules.Koszul

namespace SteinbergForms.Lam.Graphs
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Lam Filter Topology Finset
open SteinbergRankThree (Bop)

noncomputable section

variable {K : Lin} [Tensor K] [ValuedField K] {M κ : Type*} [AddCommGroup M] [Module (Bop K)ᵐᵒᵖ M] (d : Module.End (Bop K)ᵐᵒᵖ M)
  {A B : Submodule (Bop K)ᵐᵒᵖ M}

def hom (A : Submodule (Bop K)ᵐᵒᵖ M) : ℝ := realModuleDim₂ A - 2 * realModuleDim₂ (A.map d)

theorem hom_nonneg (f : dim A ≠ ⊤) (h : A.map d ≤ A ⊓ LinearMap.ker d) : 0 ≤ hom d A := by
  unfold hom; linarith [realModuleDim_map_add_ker f d, realModuleDim_mono₂ (dim_ne_top_of_le f inf_le_left) h]

theorem hom_nonpos (f : dim A ≠ ⊤) (h : A ⊓ LinearMap.ker d ≤ A.map d) : hom d A ≤ 0 := by
  unfold hom; linarith [realModuleDim_map_add_ker f d, realModuleDim_mono₂ (dim_map_ne_top f d) h]

theorem almost_of_hom (f : dim A ≠ ⊤) (h : A.map d ≤ A ⊓ LinearMap.ker d) (l : hom d A ≤ 0) : Almost (A ⊓ LinearMap.ker d) (A.map d) := by
  have g := dim_ne_top_of_le f (inf_le_left (b := LinearMap.ker d))
  refine .of_dim_le g ?_
  rw [inf_eq_right.2 h, ← ofReal_realModuleDim g, ← ofReal_realModuleDim (dim_map_ne_top f d)]
  exact ENNReal.ofReal_le_ofReal (by unfold hom at l; linarith [realModuleDim_map_add_ker f d])

theorem hom_add_le (a : dim A ≠ ⊤) (b : dim B ≠ ⊤) : hom d A + hom d B ≤ hom d (A ⊔ B) + hom d (A ⊓ B) := by
  simp only [hom, Submodule.map_sup]
  linarith [realModuleDim_sup_add_inf₂ a b, realModuleDim_sup_add_inf₂ (dim_map_ne_top a d) (dim_map_ne_top b d),
    realModuleDim_mono₂ (dim_ne_top_of_le (dim_map_ne_top a d) inf_le_left) (Submodule.map_inf_le d (p := A) (q := B))]

theorem hom_le (b : dim B ≠ ⊤) (l : A ≤ B) : hom d A ≤ hom d B + (realModuleDim₂ B - realModuleDim₂ A) := by
  unfold hom
  linarith [realModuleDim_map_add_ker b d, realModuleDim_map_add_ker (dim_ne_top_of_le b l) d, realModuleDim_mono₂ (dim_ne_top_of_le b inf_le_left) (inf_le_inf_right (LinearMap.ker d) l)]

theorem hom_le_of_slabs {F B : ℕ → Submodule (Bop K)ᵐᵒᵖ M} {N Y n} (f : ∀ k, dim (F k) ≠ ⊤) (a : ∀ k, B k ≤ F k) (b : ∀ k, F (k + 1) ≤ B k)
    (small : ∀ k, N ⊓ B k ≤ F (k + 1)) (big : ∀ k, F k ≤ Y ⊓ F k ⊔ B k) (pos : ∀ k, 0 ≤ hom d (B k)) (neg : ∀ k, hom d (F k) ≤ 0) (last : F n = ⊥) :
    hom d (N ⊓ F 0) ≤ realModuleDim₂ (Y ⊓ F 0) - realModuleDim₂ (N ⊓ F 0) := by
  suffices Monotone fun k => hom d (N ⊓ F k) - (realModuleDim₂ (Y ⊓ F k) - realModuleDim₂ (N ⊓ F k)) from
    sub_nonpos.1 ((this n.zero_le).trans (by simp [last, hom]))
  refine monotone_nat_of_le_succ fun k => ?_
  have g {A} (l : A ≤ F k) := dim_ne_top_of_le (f k) l
  have e : N ⊓ F k ⊓ B k = N ⊓ F (k + 1) := le_antisymm (fun s m => ⟨m.1.1, small k ⟨m.1.1, m.2⟩⟩) fun s m => ⟨⟨m.1, a k (b k m.2)⟩, b k m.2⟩
  have x := hom_add_le d (g (inf_le_right (a := N))) (g (a k))
  have y := realModuleDim_sup_add_inf₂ (g (inf_le_right (a := N))) (g (a k))
  rw [e] at x y
  linarith [pos k, neg k, hom_le d (f k) (sup_le (inf_le_right (a := N)) (a k)), realModuleDim_sup_add_inf₂ (g (inf_le_right (a := Y))) (g (a k)),
    realModuleDim_mono₂ (g (sup_le inf_le_right (a k))) (big k),
    realModuleDim_mono₂ (g (inf_le_right.trans (a k))) (le_inf (inf_le_inf_left Y ((b k).trans (a k))) (inf_le_right.trans (b k)))]

theorem eventually_dim_le [Fintype κ] (f : dim A ≠ ⊤) {C : κ → ℝ → Submodule (Bop K)ᵐᵒᵖ M} (full : ∀ x ε, Full (C x ε)) (mono : ∀ x, Monotone (C x))
    (h : ∀ x s, (∀ ε > 0, s ∈ C x ε) → s ∈ B) {η} (p : 0 < η) : ∀ᶠ ε in 𝓝[>] 0, realModuleDim₂ (⨆ x, A ⊓ C x ε) ≤ realModuleDim₂ (A ⊓ B) + η := by
  obtain ⟨δ, o, l⟩ := exists_pos_mul_lt p (Fintype.card κ)
  have g (B) := dim_ne_top_of_le f (inf_le_left (b := B))
  have this (x) : ∀ᶠ ε in 𝓝[>] 0, dim ((A ⊓ C x ε).map B.mkQ) ≤ .ofReal δ := by
    have : Nonempty (Set.Ioi (0 : ℝ)) := ⟨1, by simp⟩
    have k := dim_inf_iInf_of_directed f (B := fun ε : Set.Ioi (0 : ℝ) => C x ε) (full x ·) (Monotone.directed_ge fun _ _ l => mono x l)
    obtain ⟨ε, l⟩ := iInf_lt_iff.1 (k.ge.trans_lt (ENNReal.lt_add_right (g _) (ENNReal.ofReal_pos.2 o).ne'))
    filter_upwards [Ioo_mem_nhdsGT ε.2] with t r
    refine ENNReal.le_of_add_le_add_right (g (⨅ ε : Set.Ioi (0 : ℝ), C x ε)) (le_trans ?_ (l.le.trans (add_comm ..).le))
    refine le_trans (add_le_add le_rfl (dim_mono fun s m => ?_)) ((dim_quot_add _ B).trans_le (dim_mono (inf_le_inf_left A (mono x r.2.le))))
    have := (Submodule.mem_iInf _).1 m.2
    exact ⟨⟨m.1, this ⟨t, r.1⟩⟩, h x s fun ε p => this ⟨ε, p⟩⟩
  filter_upwards [eventually_all.2 this] with ε h
  have le : ⨆ x, A ⊓ C x ε ≤ A := iSup_le fun _ => inf_le_left
  have : realModuleDim₂ ((⨆ x, A ⊓ C x ε).map B.mkQ) ≤ Fintype.card κ * δ := ENNReal.toReal_le_of_le_ofReal (by positivity) <| by
    rw [Submodule.map_iSup]; exact (dim_iSup_le _).trans ((sum_le_sum fun x _ => h x).trans (by simp))
  linarith [rdim_map_mkQ_add_rdim_inf (dim_ne_top_of_le f le) B, realModuleDim_mono₂ (g B) (inf_le_inf_right B le)]

variable {l : ℕ} {A B : ℕ → Submodule (Bop K)ᵐᵒᵖ M} {q : Fin l → Module.End (Bop K)ᵐᵒᵖ M}

variable (l A) in
def chains : Submodule (Bop K)ᵐᵒᵖ (Finset (Fin l) → M) := .pi .univ (A #·)

@[simp] theorem mem_chains {f} : f ∈ chains l A ↔ ∀ S, f S ∈ A #S := by simp [chains]

theorem chains_mono (h : ∀ k, A k ≤ B k) : chains l A ≤ chains l B := Submodule.pi_mono fun _ _ => h _

theorem chains_inf : chains l A ⊓ chains l B = chains l fun k => A k ⊓ B k := by ext; simp [forall_and]

theorem chains_sup : (chains l fun k => A k ⊔ B k) ≤ chains l A ⊔ chains l B := fun f m => by
  choose x a y b e using fun S => Submodule.mem_sup.1 (mem_chains.1 m S)
  exact Submodule.mem_sup.2 ⟨x, mem_chains.2 a, y, mem_chains.2 b, funext e⟩

theorem chains_ne_top (f : ∀ k, dim (A k) ≠ ⊤) : dim (chains l A) ≠ ⊤ := by simp [chains, dim_pi, f]

theorem realDim_chains (f : ∀ k, dim (A k) ≠ ⊤) : realModuleDim₂ (chains l A) = ∑ S : Finset (Fin l), realModuleDim₂ (A #S) := by
  rw [realModuleDim₂, chains, dim_pi, ENNReal.toReal_sum fun _ _ => f _]; rfl

theorem map_chains (c : ∀ c c', Commute (q c) (q c')) (h : ∀ c k, ∀ s ∈ A k, q c s ∈ A (k + 1)) :
    (chains l A).map (kosMap q) ≤ chains l A ⊓ LinearMap.ker (kosMap q) := Submodule.map_le_iff_le_comap.2 fun f m =>
  ⟨mem_chains.2 fun _ => kos_mem fun c o => card_erase_add_one o ▸ h c _ _ (mem_chains.1 m _), kos_kos c f⟩

variable (q A) in
def Acyclic : Prop := Almost (chains l A ⊓ LinearMap.ker (kosMap q)) ((chains l A).map (kosMap q))

theorem Acyclic.quotient {N} (a : Acyclic A q) (b : Acyclic (A · ⊓ N) q) (c : ∀ c c', Commute (q c) (q c')) (h : ∀ c k, ∀ s ∈ A k, q c s ∈ A (k + 1))
    {f} (m : ∀ S, f S ∈ A #S) (z : ∀ S, kos q f S ∈ N) :
    ∀ᶠ d in denominators K, ∃ x : Finset (Fin l) → M, ∀ S, x S ∈ A #S ∧ MulOpposite.op d • f S - kos q x S ∈ N := by
  have k := map_chains c h ⟨f, mem_chains.2 m, rfl⟩
  refine denominators.join ((b.eventually _ ⟨mem_chains.2 fun S => ⟨mem_chains.1 k.1 S, z S⟩, k.2⟩).mono fun d ⟨y, n, e⟩ => ?_)
  replace n := mem_chains.1 n
  refine (a.eventually (MulOpposite.op d • f - y) ⟨mem_chains.2 fun S => sub_mem (Submodule.smul_mem _ _ (m S)) (n S).1,
    LinearMap.mem_ker.2 (by rw [map_sub, map_smul, e, sub_self])⟩).mono fun d' ⟨x, o, e⟩ => ⟨x, fun S => ⟨mem_chains.1 o S, ?_⟩⟩
  rw [show kos q x = _ from e]
  simpa [mul_smul, smul_sub] using N.smul_mem (MulOpposite.op d') (n S).2

end

end SteinbergForms.Lam.Graphs

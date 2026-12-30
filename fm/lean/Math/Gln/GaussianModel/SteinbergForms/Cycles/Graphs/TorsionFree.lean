import Gln.GaussianModel.SteinbergForms.Cycles.Graphs.EdgeSliding
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Stars.Exactness.FrameFamilies

namespace SteinbergForms.Lam.Graphs
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts Filter Topology MeasureTheory Function
open SteinbergRankThree (AdicField ℓ Bop)
open scoped NNReal Pointwise
open Finset
open GaussianFoundations.Galois

variable {K : Lin} [Tensor K] {V E : Type}

theorem inf_sup_spaces [Complete K] {G : DimGroup} {P : Type} [MulAction G P] {T : V → Frame K G P} (d : Pairwise fun u v => Disjoint (T u).sites (T v).sites)
    {X : E → K.Sub Unit} (h : ∀ b v, X b ≤ (T v).space ∨ On (T v).sitesᶜ (X b)) (A : Finset V) (s : Finset E) :
    letI Y := A.inf fun v => (T v).space; Y ⊓ s.sup X = s.sup (Y ⊓ X ·) := by
  induction A using cons_induction with
  | empty => simp
  | cons v A n ih =>
    simp only [inf_cons, inf_assoc, ih]
    exact SteinbergRankThree.Picard.Stars.inf_finsetSup_of_on (T v).on_space (fun b => (h b v).imp inf_le_of_right_le ((On _).inf
      (inf_induction (p := (On _ ·)) (by simp) (fun _ a _ => (On _).inf a) fun u m => On.mono (T u).on_space (d (by grind)).subset_compl_right))) s

theorem ne_zero_smul {G : DimGroup} {β : Cell G} {g : G} : β ≠ 0 → g • β ≠ 0 := mt fun e => Cell.ext fun u a => by
  simpa using congrArg ((g * u, a) ∈ ·) e

variable [Datum] {σ : Scale} [ValuedField K] [AdicField σ K]

section

variable [Fintype V] [DecidableEq V] [Fintype E] {e : E → Edge V} {α : E → Cell 𝔾} {L : Cuts K (V → Hs₂) (V → LeafGroup)}

theorem iInf_le_jointKer (h : IsForest e) (start : ∀ k, ∃ a, (e k).start = .inl a) {β : Cell 𝔾} (n : β ≠ 0) (v) :
    ⨅ x, fullHull (jointKer L e (α ·) ⊔ Edge.ker ⟨.inr x, v⟩ L β) ≤ jointKer L e (α ·) := fun s m => mem_jointKer.2 fun δ t Z z mem => by
  obtain ⟨⟨u, b⟩, cell⟩ : ∃ p, p ∈ β := by by_contra! k; exact n (Cell.le_zero.1 fun p m => k p m)
  obtain ⟨R, r⟩ := exists_region (Classical.arbitrary Hs₂)
  refine mem_of_boxes (v := v) (g := 1) (ε := 1) h start ⟨_, r⟩ (Cell.pos cell) (only_univ_cut z s) fun y _ => only_mem_of_fine z ?_
  have this (g : V → LeafGroup) : ∃ x ε, Edge.addr ⟨.inr x, v⟩ ε g = u ∧ Edge.dist ⟨.inr x, v⟩ ε = Edge.dist ⟨.inr (1, y), v⟩ 1 := by
    obtain ⟨g', y', eq⟩ := exists_place ((u : Gd)⁻¹ • place (g v) y)
    obtain ⟨ε, a, rfl⟩ := smul_place_eq_iff.1 (eq_inv_smul_iff.1 eq)
    exact ⟨(g', y'), ε, a.symm, by ext; simp [Edge.dist, Edge.base]⟩
  choose x ε addr dist using this
  have o (g) := β.isOpen.preimage ((Edge.continuous_addr ⟨.inr (x g), v⟩ (ε g)).prodMk (continuous_const (y := b)))
  obtain ⟨S, cover⟩ := L.bounded.elim_finite_subcover _ o fun g _ => Set.mem_iUnion.2 ⟨g, by rwa [Set.mem_preimage, addr]⟩
  filter_upwards [S.eventually_all.2 fun g _ => fine_mem (o g).measurableSet] with Y same sub
  obtain ⟨g, a, c⟩ := Set.mem_iUnion₂.1 (cover (subset_closure (Y.subset Y.mem)))
  refine Eventually.mono (f := denominators K) ((Submodule.mem_iInf _).1 m (x g)) fun d m => subset_closure ?_
  obtain ⟨p, hp, q, hq, eq⟩ := Submodule.mem_sup.1 m
  rw [← map_smul, ← eq, map_add, ← dist g]
  exact Submodule.add_mem_sup (mem_jointKer.1 hp δ t _ Y.measurable fun g m => mem g (sub m)) (Edge.mem_ker.1 hq _ _ _ Y.measurable fun k m => (same g a k m).2 c)

end

variable (K) in
theorem eventually_noTorsion : ∀ᶠ U in (𝓝 (1 : 𝔾)).smallSets, ∀ᶠ b : ℝ in atTop, ∀ (V E : Type) [Fintype V] [Fintype E] (F : Forest 𝔾 V E) T,
    F.Wide ⟨frames K, b, U⟩ T → ∀ v, ∀ β ≠ 0, letI N := univ.sup fun e => F.diag T e (F.cell e); Frame.joint T ⊓ ⨅ x, N ⊔ (T v).K x β ≤ N := by
  refine (eventually_fits K).mono fun U h => h.mono fun b fits V E _ _ F T h v β n => ?_
  classical
  have split (x) := inf_sup_spaces h.sites (X := Option.elim' ((T v).K x β) fun e => F.diag T e (F.cell e)) (by
    rintro (_ | k) u
    · exact (eq_or_ne v u).imp (fun e : v = u => e ▸ (T v).K_le x β) fun n => On.mono ((T v).on_K x β) (h.sites n).subset_compl_right
    by_cases! e : F.src k = u ∨ F.tip k = u
    · exact .inl (by obtain rfl | rfl := e <;> simp)
    exact .inr (On.mono (Frame.on_D ..) (Set.union_subset (h.sites e.1).subset_compl_right (h.sites e.2).subset_compl_right))) univ univ
  obtain ⟨T, g, rfl⟩ := exists_family h.1
  have space : (univ.inf fun v => ((T v).frame.translate (g v)).space) = T.source.space := joint_eq T g
  refine le_trans ?_ ((T.source.sub_mono (iInf_le_jointKer (isForest_edges F) (fun _ => ⟨_, rfl⟩) (β := g v • β) (ne_zero_smul n) v)).trans ((fits h).sub_jointKer_le.trans
    (iSup_le fun k => le_sup_of_le (mem_univ k) ((ofEdge_back T g (src_ne F k) _).trans_le inf_le_right))))
  rw [T.source.sub_iInf fun _ => full_fullHull _, joint_eq]
  refine le_inf inf_le_left (le_iInf fun x => (inf_le_inf_left _ (iInf_le _ (place x.1 x.2))).trans ?_)
  replace split := split (place x.1 x.2)
  simp only [space, sup_univ_eq_iSup, iSup_option, Option.elim'_none, Option.elim'_some] at split ⊢
  rw [sup_comm, split]
  refine le_trans (sup_le ?_ (iSup_le fun k => ?_)) (T.source.sub_mono (almost_iff_le.1 (.of_le le_rfl)))
  · exact (T.sub_ker_cell x v (g v • β)).ge.trans (T.source.sub_mono le_sup_right)
  · exact (ofEdge_back T g (src_ne F k) _).ge.trans (T.source.sub_mono (le_sup_of_le_left (ker_le_jointKer (e := edges F) (α := fun k => back g (F.src k) (F.tip k) (F.cell k)) k)))

end SteinbergForms.Lam.Graphs

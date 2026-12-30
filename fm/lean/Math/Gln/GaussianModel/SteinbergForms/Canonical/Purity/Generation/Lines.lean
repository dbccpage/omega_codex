import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Generation.IdealTransfer

namespace SteinbergForms.Canonical.Folding
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filling Filter Topology PairedFactors
open Cover.Lengths (sections value)
open Lin.Map (image_le_iff image_mono image_comp)
variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {X : Target Y} {s : Scales} {U V : Set Site} {A B : Y.Pt → K.Sub Unit}
  {w v : Width} {b τ τ' d t u : ℝ}

theorem IsExpr.sup (a : IsExpr X A) (b : IsExpr X B) : IsExpr X fun y => A y ⊔ B y := fun e p => by
  obtain ⟨ι, _, T, ψ, R, f, a⟩ := a _ (half_pos p)
  obtain ⟨κ, _, N, χ, S, g, b⟩ := b _ (half_pos p)
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim T N, Sum.elim ψ χ, (relOfMat (.fst + .snd)).relComp ((R.relProd S).relComp (relOfMat (.pull (Equiv.sumProdDistrib ι κ Unit))).relSymm),
    Sum.rec f g, le_trans ?_ ((add_le_add a b).trans_eq (add_halves e))⟩
  rw [← Weight.map_add]; refine Weight.mono _ fun y => ?_
  have : (Stalk.block (Sum.elim T N) (Sum.elim ψ χ) (X.pt y)).comap (.pull (Equiv.sumProdDistrib ι κ Unit)) = (Stalk.block T ψ (X.pt y)).prod (Stalk.block N χ (X.pt y)) := by
    ext; simp [Stalk.block]
  rw [relImage_relComp, relImage_relComp, relImage_relSymm, relPreimage_relOfMat, this, relImage_relProd, relImage_relOfMat, ← Lin.Sub.sup_eq_map]; exact dist_sup_sup ..

namespace Generate

theorem line_pull (ℓ : Line X U B w b τ) {φ : K.Map Unit Unit} (c : V.Countable) (l : U ⊆ V) (a : Fam Y V A) (o : On V φ.graph) (le : ∀ y, φ.preimage (B y) ≤ A y) (wide : w ≤ v)
    (thick : τ ≤ τ') : Nonempty (Line X V A v b τ') :=
  ⟨{ ℓ with
    f := ℓ.f.comp φ, countable := c, fam := a, subset := ℓ.subset.trans l, on_f := Class.HasMap.comp (On.mono ℓ.on_f l) o, on_E := On.mono ℓ.on_E (by gcongr)
    width_le := ℓ.width_le.trans wide, peak_le i := (ℓ.peak_le i).trans thick, range_le := (image_comp ..).trans_le ((image_mono _ le_top).trans ℓ.range_le)
    le y := (Lin.Map.preimage_comp ..).trans_le ((Lin.Map.preimage_mono _ (ℓ.le y)).trans (le y)) }⟩

set_option maxHeartbeats 400000 in
theorem line_pad (ℓ : Line X U B w b τ) (r : Reader X) {g : Equiv.Perm Site} {ψ} (f : X.V.Fits r.R ψ) (far : Disjoint (Y.sites ∪ U) (g '' r.R.sites)) (p : d ∈ Set.Ioc 0 ℓ.d)
    (wide : ∀ i, w i + r.R.width i + X.V.bound * ψ.peak i ≤ v i) (thick : ∀ i, τ + X.V.bound * ψ.peak i ≤ τ') :
    Nonempty (Line X (U ∪ g '' r.R.sites) (r.pad g (ψ.lower d) B) v (b * (r.R.unit * ψ.area)) τ') := by
  have c : IsCompl (perm g r.R.space) (perm g r.pack.φ.ker) := .of_eq 
    (by rw [← Hom.map_inf, r.pack.compl.inf_eq_bot]; simp) (by rw [← Hom.map_sup, r.pack.compl.sup_eq_top]; simp)
  have o₁ := On.image r.R.on_space g
  have o : On (g '' r.R.sites) (projAlong c).graph := hasMap_projAlong c o₁ (On.image r.on_ker g)
  have dU : Disjoint U _ := far.mono_left le_sup_right
  have := ℓ.on_f; have := ℓ.subset
  refine ⟨{
    L := Fin.cons (r.R.move g) ℓ.L, χ := Fin.cons ψ ℓ.χ, d, sites := ℓ.sites ∪ g '' r.R.sites, E := ℓ.E, f := ℓ.f.comp (projAlong c), pos := p.1
    countable := ℓ.countable.union (r.R.countable.image g), fam := ℓ.fam.inl.sup (r.fam_Z (X.lower f d) (far.mono_left le_sup_left)).inr.pow
    fits := Fin.cases (X.move f g) ℓ.fits, on := Fin.cases le_sup_right fun j => le_sup_of_le_left (ℓ.on j), subset := by gcongr
    apart := pairwise_fin_succ_iff.2 ⟨fun j => dU.mono_left ((ℓ.on j).trans this), fun j => (dU.mono_left ((ℓ.on j).trans this)).symm, ℓ.apart⟩
    on_f := Class.HasMap.comp (On.inl ℓ.on_f) (On.inr o), on_E := On.mono ℓ.on_E fun x m => ⟨.inl m.1, (·.elim m.2 (dU.notMem_of_mem_left m.1))⟩
    width_le i := ?_, peak_le i := ?_, rk_le := ?_, range_le := ?_, le y x m := ?_ }⟩
  · have := ℓ.width_le i; simp [Fin.sum_univ_succ] at this ⊢; linarith [wide i]
  · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]; linarith [thick i, ℓ.peak_le i]
  · have := r.R.unit_pos; have := ψ.area_nonneg
    grw [← ℓ.rk_le]; simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Stalk.move_unit]; apply le_of_eq; ring
  · have a : ℓ.f.image (perm g r.R.space) ≤ (perm g r.R.space).pow _ := by
      simpa using SteinbergForms.Twigs.image_pow_le (On.indep ℓ.on_f o₁ dU)
    rw [Lin.Map.range, image_comp, show (projAlong c).image ⊤ = perm g r.R.space by simp [image_projAlong]]
    refine (le_inf ((image_mono _ le_top).trans ℓ.range_le) a).trans ?_
    rw [inf_assoc, ← pow_inf]; gcongr
    exact Finset.le_inf (Fin.cases (fun _ => inf_le_right) fun j _ => inf_le_of_left_le (Finset.inf_le (f := fun j => (ℓ.L j).space) (Finset.mem_univ j)))
  have k : projAlong c x ∈ B y ⊔ (perm g (r.Z (ψ.lower d) y)).pow Unit := ℓ.Γ_le
    (Δ := Finset.univ.sup fun j => ((Fin.cons (r.R.move g) ℓ.L : _ → Stalk ..) j).K (X.pt y) (((Fin.cons ψ ℓ.χ : _ → Cell _) j).lower d)) (Finset.sup_le (Fin.cases (fun _ => le_sup_of_le_right ((perm g).mono le_sup_left))
    fun j _ => le_sup_of_le_left (((ℓ.L j).K_anti _ (Cell.lower_le_lower le_rfl p.2)).trans (ℓ.le_ker j y)))) (On.compl (On.image (r.on_Z ..) g) dU) (by rwa [Lin.Map.preimage_comp, Lin.Map.mem_preimage] at m)
  simpa [Reader.pad] using add_mem k (le_sup_right (a := B y) (show x - projAlong c x ∈ (perm g (r.Z (ψ.lower d) y)).pow Unit by rw [pow_unit]; exact (perm g).mono le_sup_right (sub_projAlong_mem c x)))

theorem line_count (packs : X.Packs s.div) (ℓ : Line X U B w b τ) (far : Disjoint Y.sites U) (p : v.Pos) (q : 0 ≤ w) (l : ∀ i, τ ≤ v i) :
    exc (Y.frame (s.div v)) (sections Y _ B) ≤ b * rk (Y.frame (s.div (v + w))) := by
  obtain ⟨P, off⟩ := packs v p U ℓ.countable
  have d : Disjoint P.R.sites U := P.sites_eq ▸ far.union_left off.symm
  obtain ⟨Δ, star, jets⟩ := X.root P.is (ℓ.isStar P.mem ![] ![] (by simp) d (by simp) Subsingleton.pairwise (by simpa [P.width_eq] using l))
  have few : exc P.R.space (ℓ.Γ Δ) ≤ b * (P.R.unit * X.G.vol (v + w)) := by simpa using ℓ.star (u := v + w) star d (by simp) (by simp [P.width_eq, Pi.le_def])
  have onto : P.φ.image P.R.space = Y.frame _ ⊓ P.Q.pow _ := by
    simpa [← P.compl.sup_eq_top, Lin.Map.image_sup, Lin.Map.range, show P.φ.image P.φ.ker = ⊥ from le_bot_iff.1 (image_le_iff.2 le_rfl)] using congr(span $P.onto)
  have le : P.φ.image (ℓ.Γ Δ) ≤ sections Y _ B := le_inf ((image_mono _ le_top).trans (by simpa using congr(span $P.onto).trans_le (by simp))) <| le_iInf fun E => by
    let r : Reader X := ⟨P, E, (act_mono _ (lat_le_ball _)).trans (s.jet_ball ..)⟩
    have null (A) : r.null A = ((Y.gauss.jet _ E).comp P.φ).preimage ((value Y A).pow _) := by ext; simp [Reader.null, wide_apply, Reader.ρ, r, mem_pow]
    have := ℓ.le_sections (r.sections d) (.bot (U := ∅)) (Δ := Δ) (by
      have e (y) : (Finset.univ.sup fun i => (Fin.append ![] ℓ.L i).K (X.pt y) (Fin.append ![] ℓ.χ i)) = Finset.univ.sup fun j => (ℓ.L j).K (X.pt y) (ℓ.χ j) :=
        eq_of_forall_ge_iff fun _ => by simp only [Finset.sup_le_iff, Fin.forall_fin_add, Fin.append_right]; simp
      refine le_trans (by simpa only [null, e, image_le_iff] using jets E) ((r.sections d).mono (A := fun y => Finset.univ.sup fun j => (ℓ.L j).K (X.pt y) (ℓ.χ j))
        (.finsetSup fun j _ => (X.fam (ℓ.fits j) (far.mono_right ((ℓ.on j).trans ℓ.subset))).mono ((ℓ.on j).trans ℓ.subset)) ((ℓ.fam_ker far).sup .bot)
        fun y => le_sup_of_le_left (Finset.sup_mono_fun fun j _ => (ℓ.L j).K_anti _ (Cell.lower_le_self ..))))
    rw [image_le_iff, ← Lin.Map.preimage_comp, ← null]; simpa using this
  have k := (excess_image_le₂ P.φ P.R.space le).trans few
  have pos := P.R.unit_pos
  rw [Scales.unit_eq] at pos k
  rw [onto, excess_inf_pow₂ (On.inl (Y.on_frame _)) (ℓ.fam.reads.on_sections ℓ.countable ℓ.fam.on) (On.compl P.on_Q (P.disjoint.union_left off))] at k
  rw [s.rk_frame X (w := v + w) fun i => add_pos_of_pos_of_nonneg (p i) (q i)]
  exact le_of_mul_le_mul_left (k.trans_eq (by ring)) (pos_of_mul_pos_left pos (s.unit_pos Y).le)

theorem excess_frame_level_sec_le_size (packs : X.Packs s.div) (ℓ : Line X U B (fun _ => u) b τ) (far : Disjoint Y.sites U) (p : 0 < t) (q : 0 ≤ u) (l : τ ≤ t) :
    exc (Y.frame (level s n t)) (sec Y s t B) ≤ b * size Y s (t + u) := line_count (v := fun _ => t) packs ℓ far (fun _ => p) (fun _ => q) fun _ => l

end Generate
end SteinbergForms.Canonical.Folding

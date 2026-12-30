import Gln.Reciprocity.FontaineMazur.Zeros.PowersOfCurve.Basic
import Gln.Reciprocity.FontaineMazur.Zeros.PowersOfCurve.Slabs

open MetricLattice Finset

namespace FontaineMazurTheory.Zeros

open Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {G : Ground Λ} {Q : Form K} {ι : Type} [Countable ι]
  [DecidableEq ι] {E : ι → ι → Pt K → ℝ} {β A B e : ℝ} {s : Finset ι} {j : ι} {P P' D D' : ι → Pt K → ℝ} {Ψ : Pt K → ℝ}
  {F : Flag K G j} {x : Pt K} {U U' Y Y' H : G.Sub}

namespace Flag

theorem leads_self (h : G.IsSupportedOnFactors {j}ᶜ Y) (fin : Y.FinDeg) : F.Leads x Y Y := fun _ pos =>
  ⟨Y, fin, h, (relVal_nonpos_iff.2 le_rfl).trans pos.le, 1, one_pos, fun _ _ _ _ _ _ => inf_le_of_left_le le_sup_right⟩

omit [DecidableEq ι] in
theorem Leads.of_le (h : F.Leads x U Y) (le : U' ≤ U) : F.Leads x U' Y := fun ε pos =>
  let ⟨Y', fin, hY, near, η, hη, h⟩ := h ε pos
  ⟨Y', fin, hY, near, η, hη, fun L ψ hL hψ allowed thin => (inf_le_inf_right _ le).trans (h L ψ hL hψ allowed thin)⟩

theorem Leads.inf (h : F.Leads x U Y) (h' : F.Leads x U' Y') : F.Leads x (U ⊓ U') (Y ⊓ Y') := by
  intro ε pos
  obtain ⟨T, fin, hT, near, η, hη, h⟩ := h _ (half_pos pos)
  obtain ⟨T', fin', hT', near', η', hη', h'⟩ := h' _ (half_pos pos)
  obtain ⟨θ, hθ, both⟩ := eventually_thinFunctionsFilter.1 ((thinFunctionsFilter_thin (x := x) hη).and (thinFunctionsFilter_thin hη'))
  refine ⟨T ⊓ T', fin.inf fin', hT.inf hT', ?_, θ, hθ, fun L ψ hL hψ allowed thin => ?_⟩
  · linarith [relVal_inf_add_relVal_sup_le T Y T' Y', relVal_nonneg (T ⊔ T') (Y ⊔ Y')]
  · rw [((F.on_step _).distributes hT hT').sup_inf, inf_inf_distrib_right]
    exact inf_le_inf (h L ψ hL hψ allowed (both ψ thin).1) (h' L ψ hL hψ allowed (both ψ thin).2)

theorem leads_finsetInf {κ : Type*} {t : Finset κ} {U Y : κ → G.Sub} (h : ∀ a ∈ t, F.Leads x (U a) (Y a)) :
    F.Leads x (t.inf U) (t.inf Y) := by
  induction t using Finset.cons_induction with
  | empty => exact leads_self Ground.on_top .top
  | cons a t _ ih =>
    rw [inf_cons, inf_cons]
    exact (h a (mem_cons_self ..)).inf (ih fun b hb => h b (mem_cons_of_mem hb))

theorem Leads.sup {o : ι} (h : F.Leads x U Y) (ne : j ≠ o) (hU : G.IsSupportedOnFactors {o}ᶜ U) (hH : G.IsSupportedOnFactors {o} H) (fin : H.FinDeg) :
    F.Leads x (U ⊔ H) (Y ⊔ H) := by
  intro ε pos
  obtain ⟨T, finT, hT, near, η, hη, h⟩ := h ε pos
  refine ⟨T ⊔ H, finT.sup fin, hT.sup (hH.mono (by simpa using ne)), (relVal_sup_sup_le ..).trans near, η, hη,
    fun L ψ hL hψ allowed thin => ?_⟩
  calc _ ≤ (H ⊔ U) ⊓ (H ⊔ F.step L) := inf_le_inf (sup_comm ..).le le_sup_right
    _ = H ⊔ U ⊓ F.step L := (hH.distributes hU ((F.on_step L).mono (by simpa using ne.symm))).sup_inf.symm
    _ ≤ _ := by rw [sup_comm H, ← sup_assoc]; exact sup_le_sup_right (h L ψ hL hψ allowed thin) _

end Flag

namespace Curves

variable (C : Curves G Q ι)

theorem leads_space (hj : j ∈ s) (h : ∀ l ∈ s, j ≠ l →
    F.Leads x (C.link j l (E j l) ⊓ (C.old l (P l) ⊓ C.far l (D l))) (C.old l (P' l) ⊓ C.far l (D' l))) :
    F.Leads x (C.space E s P D) (C.space E (s.erase j) P' D') := by
  have link {i l} (hi : i ∈ s) (hl : l ∈ s) : C.space E s P D ≤ C.link i l (E i l) :=
    inf_le_of_left_le (inf_le_of_le hi (inf_le hl))
  refine (Flag.Leads.inf (Flag.leads_finsetInf fun i hi => Flag.leads_finsetInf fun l hl =>
    Flag.leads_self ((C.on_link i l (E i l)).mono (by grind)) (C.degGE_link ..).1)
    (Flag.leads_finsetInf fun l hl => h l (mem_of_mem_erase hl) (ne_of_mem_erase hl).symm)).of_le (le_inf ?_ ?_)
  · exact Finset.le_inf fun i hi => Finset.le_inf fun l hl => link (mem_of_mem_erase hi) (mem_of_mem_erase hl)
  · exact Finset.le_inf fun l hl => le_inf (link hj (mem_of_mem_erase hl)) (C.space_le (mem_of_mem_erase hl))

omit [Countable ι] [DecidableEq ι] in
private theorem room_for_edge (hE : Edges Q β E) (h : Ample Q β A B s P D) (hj : j ∈ s) : A + β < 1 := by
  have : (1 : ℝ) ≤ #s := mod_cast card_pos.2 ⟨j, hj⟩
  nlinarith [h.room j hj, deg_nonneg (h.test j).nonneg, hE.pos]

theorem baseCurveFlag_leads_space_erase (hE : Edges Q β E) (h : Ample Q β 0 0 s P 0) (hj : j ∈ s) (x : Pt K) :
    (C.baseCurveFlag j (P j)).Leads x (C.space E s P 0) (C.space E (s.erase j) (fun l => P l + left x (E j l)) 0) := by
  refine C.leads_space hj fun l _ ne ε pos => ?_
  have slight := (hE.bounded j l).isSlight (by simpa using room_for_edge hE h hj)
  obtain ⟨E', test, le, near, η, hη, lead⟩ := C.exists_testDivisor_le_of_ne ne slight x ε pos
  simp only [Pi.zero_apply, C.far_zero, inf_top_eq, baseCurveFlag]
  refine ⟨C.old l (P l + left x E'), (C.degGE_zero_copy ..).1, (C.onSingleton _ _).mono (by simpa using ne), ?_, η, hη,
    fun L ψ hL hψ _ thin => ?_⟩
  · have t := (h.test l).add (slight.1.left x)
    have t' := (h.test l).add (test.left x)
    rw [relVal_of_ge (C.divisor_subspace_anti l t' t (add_le_add le_rfl (left_mono x le))), C.val_eq_max_one_sub_deg l t, C.val_eq_max_one_sub_deg l t',
      (h.test l).deg_add (slight.1.left x), (h.test l).deg_add (test.left x), deg_left, deg_left]
    clear * - near pos
    grind
  · rw [inf_right_comm, ← add_assoc]
    exact lead ((h.test j).add hL) (h.test l) hψ thin

theorem leads_far (hE : Edges Q β E) (h : Ample Q β A B s P D) (hj : j ∈ s) (x : Pt K) :
    (C.farFlag j (P j) (D j)).Leads x (C.space E s P D) (C.space E (s.erase j) P fun l => D l + left x (E j l)) := by
  refine C.leads_space hj fun l _ ne => ?_
  have away : ({l} : Set ι) ⊆ {j}ᶜ := by simpa using ne
  rw [inf_left_comm]
  refine (Flag.leads_self ((C.onSingleton l _).mono away) (C.degGE_zero_copy ..).1).inf fun ε pos => ?_
  have hD l := (h.bounded l).toIsTestDivisor
  have room := room_for_edge hE h hj
  have slight := (hE.bounded j l).isSlight (by linarith [(h.bounded l).deg_le, deg_nonneg (hD l).nonneg])
  obtain ⟨E', test, le, near, η, hη, lead⟩ := C.link_far ne slight x ε pos
  replace le := add_le_add (le_refl (D l)) (left_mono x le)
  have t : IsSlight (D l + left x (E j l)) := ((h.bounded l).add ((hE.bounded j l).left x)).isSlight room
  have t' : IsSlight (D l + left x E') := ⟨(hD l).add (test.left x), t.admissible.mono le⟩
  refine ⟨_, C.finDeg_far l t', (C.on_far _ _).mono away, ?_, η, hη, fun L ψ hL hψ allowed thin => ?_⟩
  · have v {D} (h : IsSlight D) : val (C.far l D) = max (1 - deg D) 0 := by simpa [C.copy_zero_eq_top] using C.val_inf l .zero h
    rw [relVal_of_ge (C.far_anti l t'.1 t le), v t, v t', (hD l).deg_add (slight.1.left x), (hD l).deg_add (test.left x),
      deg_left, deg_left]
    clear * - near pos
    grind
  · simp only [farFlag, ← add_assoc] at allowed ⊢
    have away : ({j} : Set ι) ⊆ {l}ᶜ := by simpa using ne.symm
    rw [sup_comm, ((C.on_far l _).distributes ((C.onSingleton j _).mono away) ((C.on_far j _).mono away)).sup_inf, inf_left_comm,
      inf_right_comm]
    exact inf_le_inf le_sup_right ((lead ((hD j).add hL) (hD l) hψ thin allowed t').trans (sup_comm ..).le)

omit [DecidableEq ι] in
theorem exists_hasValues_of_leads {P : Pt K → ℝ} {ε : ℝ} (le : U ≤ C.old j P) (h : (C.farFlag j P 0).Leads 1 U Y) (pos : 0 < ε) :
    ∃ Y' : G.Sub, Y'.FinDeg ∧ G.IsSupportedOnFactors {j}ᶜ Y' ∧ relVal Y' Y ≤ ε ∧ HasValues (C.far j) U Y' := by
  obtain ⟨Y', fin, hY, near, η, hη, h⟩ := h ε pos
  refine ⟨Y', fin, hY, near, η, hη, fun ψ slight thin => ?_⟩
  have := h 0 ψ .zero slight.1
  simp only [farFlag, zero_add, C.far_zero, inf_top_eq, inf_eq_left.2 le] at this
  exact (this slight thin).trans (sup_le_sup_right inf_le_right _)

theorem val_le_of_leads {P : Pt K → ℝ} (hP : IsTestDivisor P) (lt : deg P < 1) (hU : U.DegGE 0) (le : U ≤ C.old j P)
    (fin : Y.FinDeg) (h : (C.farFlag j P 0).Leads 1 U Y) : val U ≤ sections ⊥ Y (1 - deg P) := by
  refine le_of_forall_pos_le_add fun ε pos => ?_
  obtain ⟨δ, hδ, approx⟩ := exists_sections_le_of_relVal bot_le fin (1 - deg P) pos
  obtain ⟨Y', fin', hY, near, values⟩ := C.exists_hasValues_of_leads le h hδ
  exact (C.val_le hP lt hU le hY fin' values).trans (approx _ (.bot fin') near _ le_rfl)

theorem relVal_link_le_of_leads {l : ι} (ne : j ≠ l) (hΨ : IsSlight Ψ) (hU : U.DegGE 0) (fin : Y.FinDeg)
    (h : (C.farFlag j 0 0).Leads 1 U Y) : relVal U (C.link j l Ψ) ≤ sections (C.far l Ψ) (Y ⊔ C.far l Ψ) 1 := by
  refine le_of_forall_pos_le_add fun ε pos => ?_
  have far := C.finDeg_far l hΨ
  obtain ⟨δ, hδ, approx⟩ := exists_sections_le_of_relVal le_sup_right (fin.sup far) 1 pos
  obtain ⟨Y', fin', hY, near, η, hη, values⟩ := C.exists_hasValues_of_leads (le_top.trans (C.copy_zero_eq_top j).ge) h hδ
  exact (C.relVal_link_le ne hΨ hU (hY.sup ((C.on_far l Ψ).mono (by simpa using ne))) (fin'.sup far) le_sup_right
    ⟨η, hη, fun ψ slight thin => (values ψ slight thin).trans (sup_le_sup_left le_sup_left _)⟩).trans
    (approx _ ⟨le_sup_right, far, fin'.sup far⟩ ((relVal_sup_sup_le ..).trans near) _ le_rfl)

end Curves

end FontaineMazurTheory.Zeros

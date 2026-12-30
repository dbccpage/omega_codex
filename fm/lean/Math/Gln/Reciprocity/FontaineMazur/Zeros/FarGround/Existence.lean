import Gln.Reciprocity.FontaineMazur.Zeros.FarGround.Sections
import Gln.Reciprocity.FontaineMazur.Cover.Curve
import Gln.Reciprocity.FontaineMazur.Ground.Product.DisjointFactors

namespace FontaineMazurTheory.Zeros

open Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {Q : Form K} {G : Ground Λ}

namespace Far

theorem isFar_of_isCurve {E : Bundle Λ} {S : (Pt K → ℝ) → E.Sub} (h : IsCurve V Q 1 S) (X : Scales ℕ) [X.IsFar]
    [law.Along X] : IsFar (X.farChart V) Q (fun D => X.old (S D)) (X.farSections S) := by
  have w := h.isWeakCurve
  have each : ∀ _ : ℕ, IsCurve (V.map (.id Λ)) Q 1 S := fun _ => h
  have curve : IsCurve (V.map (X.farDepthLimit Λ).hom) Q 1 (X.farSections S) :=
    Lowering.isCurve_limit (φ := fun _ => .id Λ) (fun i => (each i).1) (Lowering.hasUpperSlopes_of_isCurve each) one_pos
      (X.farLimit E) (X.farDepthLimit Λ).lim_hom
  refine ⟨⟨fun a b => by rw [h.map_sup a b, map_inf], fun a => by simpa using h.val_eq a⟩,
    ⟨curve.map_sup, fun a => by simpa using curve.val_eq a⟩, fun _ => (X.farLimit E).degGE_zero_copy _,
    fun a b => by simpa [sub_sub] using w.val_inf_farSections_eq_max X a b, fun hL hD hF hf fits => ?_,
    fun hD hL hF adm hf => w.red_eq_red_const_inf_le_far X hD.isDivisor hL.isDivisor hF.isDivisor adm hf.integrable
      hf.continuous.lowerSemicontinuous,
    fun hL hD adm le => curve.slopesLE hL hD adm (by simpa only [one_mul] using le)⟩
  refine w.red_inf_farSections_le_image X hL.isDivisor hD.isDivisor hF.isDivisor hf.integrable hf.continuous.lowerSemicontinuous
    fun y u hy hu => ?_
  have := fits y (y * u) hy hu
  rw [inv_mul_cancel_left, Pt.frequency_mul] at this
  rw [← le_sub_iff_add_le', div_le_iff₀ u.frequency_pos₂]
  exact le_of_mul_le_mul_left (by linarith) y.frequency_pos₂

variable {ι : Type} [Countable ι] {S : (Pt K → ℝ) → G.Sub}

theorem square_copy_inf_le (w : IsWeakCurve V 1 S) {i j : ι} (ne : i ≠ j) {F D D' L L' : Pt K → ℝ} (hD : IsBump D)
    (hD' : IsBump D') (fits : Fits F D D') (hL : IsDivisor L) (hL' : IsDivisor L') :
    square (fun D => (G.copy i).sub (S D)) (fun D => (G.copy j).sub (S D)) F ⊓ (G.copy i).sub (S L) ⊓ (G.copy j).sub (S L') ≤
      (G.copy i).sub (S (L + D)) ⊔ (G.copy j).sub (S (L' + D')) := by
  simpa [Tensor.square, inf_assoc] using w.square_inf_le w (G.tensor.map (G.copy₂ ne)) hD hD' fits hL hL'

theorem nonempty_curves {X : Scales ℕ} [X.IsFar] {Λ' : DepthSpace} {Δ : X.DepthLimit (fun _ => Λ) Λ'} {G' : Ground Λ'}
    (A : X.BundleLimit Δ (fun _ => G.toBundle) G'.toBundle) (w : IsWeakCurve V 1 S) {c}
    {old far : ι → (Pt K → ℝ) → G'.Sub} (h : ∀ j, IsFar c Q (old j) (far j)) (on_old : ∀ j D, G'.IsSupportedOnFactors {j} (old j D))
    (on_far : ∀ j D, G'.IsSupportedOnFactors {j} (far j D)) (old_eq : ∀ j D, A.old ((G.copy j).sub (S D)) = old j D)
    (lim : ∀ j {D}, IsTestDivisor D → A.SubLim (fun n => (G.copy j).sub (S (left (X.point n) D))) (far j D)) :
    Nonempty (Curves G' Q ι) := by
  have link_eq (i j : ι) (F) : square (old i) (old j) F =
      A.old (square (fun D => (G.copy i).sub (S D)) (fun D => (G.copy j).sub (S D)) F) := by
    simp only [square, A.constLimit_iInf, map_sup, old_eq]
  have values {j : ι} {U Y : G'.Sub} (on : G'.IsSupportedOnFactors {j}ᶜ Y) (v : HasValues (far j) U Y) :
      HasValues (fun D => (G'.split {j}).left (far j D)) U ((G'.split {j}).right Y) := by
    simpa only [fun D => (on_far j D).left, on.right] using v
  exact ⟨{
    old, far, onSingleton := on_old, on_far
    link i j := square (old i) (old j)
    on_link i j _ := .iInf fun _ => .iInf fun _ => .iInf fun _ => .iInf fun _ => .iInf fun _ =>
      ((on_old i _).mono (by simp)).sup ((on_old j _).mono (by simp))
    degGE_zero_copy j := (h j).degGE
    degGE_link i j F := link_eq i j F ▸ A.degGE_zero_copy _
    finDeg_far j := (h j).finDeg
    copy_zero_eq_top j := (h j).riemannRoch_copy.zero
    far_zero j := (h j).roch_far.zero
    link_zero i j := square_zero _ _ (h i).riemannRoch_copy.zero (h j).riemannRoch_copy.zero
    link_reflect _ _ _ := square_reflect ..
    mapSupEqInf j _ _ a b := (h j).riemannRoch_copy.sup a.isDivisor b.isDivisor
    far_anti j _ _ a b := (h j).roch_far.anti a.isDivisor b.1.isDivisor
    val_inf j _ _ a b := (h j).val_inf a.isDivisor b.1.isDivisor
    slopesLE j _ hP x _ pos := (h j).slopesLE_inf hP.isBump x pos
    slopesLE_far j := (h j).slopesLE_bot
    val_far_le s U B D hU hB hD := by
      refine ((Specialises.refl (c := c) hU).inf ?_).val_le
      induction s using Finset.cons_induction with
      | empty => exact .refl ⟨.top, by simp⟩
      | cons j s _ ih =>
        rw [Finset.forall_mem_cons] at hD
        rw [Finset.inf_cons, Finset.inf_cons]
        exact ((h j).specialises (hB j).isBump hD.1.1.isBump).inf (ih hD.2)
    exists_testDivisor_le_of_ne ne hF x ε pos := by
      obtain ⟨F', hF', le, close, η, hη, fits⟩ := exists_fits hF.1.isBump pos
      refine ⟨F', hF', le, close, η, hη, fun hL hL' hψ thin => ?_⟩
      simpa only [map_inf, map_sup, old_eq, ← link_eq] using OrderHomClass.mono A.old
        (square_copy_inf_le w ne hψ.isBump (hF'.left x).isBump (fits x _ thin) hL.isDivisor hL'.isDivisor)
    link_far {i j _} ne hF x ε pos := by
      obtain ⟨F', hF', le, close, η, hη, fits⟩ := exists_fits hF.1.isBump pos
      refine ⟨F', hF', le, close, η, hη, fun hL hL' hψ thin a b => ?_⟩
      rw [link_eq]
      exact (A.inf (A.inf (A.subLim_constLimit _) (lim i hL)) (lim j hL')).le (A.sup (lim i a.1) (lim j b.1)) <|
        .of_forall fun n => square_copy_inf_le w ne (hψ.left (X.point n)).isBump ((hF'.left x).left (X.point n)).isBump
          ((fits x _ thin).left _) (hL.left (X.point n)).isDivisor (hL'.left (X.point n)).isDivisor
    val_le {j _ _ _} hP _ hU le on hY v :=
      (h j).val_le_sections (G'.split {j}) hP hU (le.trans (on_old j _).left.ge) hY (values on v)
    relVal_link_le {i j _ _ _} ne hF hU on hY le v := by
      have right (D) : (G'.split {i}).right (old j D) = old j D := ((on_old j D).compl (by simpa)).right
      simpa only [fun D => (on_old i D).left, right] using
        (h i).relVal_square_le (h j) (G'.split {i}) hF hU hY le (values on v) }⟩

end Far

theorem exists_curves (h : G.HasCurve V Q) (ι : Type) [Countable ι] :
    ∃ (Λ' : DepthSpace) (G' : Ground Λ'), Nonempty (Curves G' Q ι) := by
  obtain ⟨S, h⟩ := h
  obtain ⟨X, _, _⟩ := law.exists_along
  obtain ⟨G', L, T, far, lim⟩ : ∃ (G' : Ground (X.farDepths Λ)) (L : X.GroundLimit (X.farDepthLimit Λ) (fun _ => G) G')
      (T : (Pt K → ℝ) → G'.Sub), Far.IsFar (X.farChart V) Q (fun D => L.old (S D)) T ∧
      ∀ {D}, IsDivisor D → L.SubLim (fun n => S (left (X.point n) D)) (T D) :=
    ⟨_, Scales.BundleLimit.groundLimit (G := fun _ => G) (X.farLimit G.toBundle), X.farSections S,
      Far.isFar_of_isCurve h X, h.isWeakCurve.subLim_farSections X⟩
  exact ⟨_, G', Far.nonempty_curves L.toBundleLimit h.isWeakCurve (fun j : ι => far.map (G'.copy j))
    (fun _ _ => G'.on_copy_self _) (fun _ _ => G'.on_copy_self _) (fun j _ => (L.rename (IndexRelabelling.factor j)).constLimit_embedding_sub _)
    fun j _ hD => (L.rename (IndexRelabelling.factor j)).sub (lim hD.isDivisor)⟩

end FontaineMazurTheory.Zeros

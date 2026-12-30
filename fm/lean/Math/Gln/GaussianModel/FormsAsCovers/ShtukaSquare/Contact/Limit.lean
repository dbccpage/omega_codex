import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Contact.FrameContinuity

noncomputable section

namespace FormsAsCovers.Blur.Contact

open Grand GaussianFoundations.Galois GaussianFoundations.Laurent Filter Topology Matrix
open GaussianFoundations hiding red
open QuaternionForms hiding red ulim
open Maass (FieldUltraproduct ulim HasLim)
open GaussianFoundations.Laurent.Converse (line mem_line line_le)

variable {I ι R F : Type} [Finite ι] {U : Ultrafilter I} {E : I → Type} [∀ i, VField (E i)] [VField F] [OpField R] (Λ : Lim U E F) {θ : Far.Pos}

def column {K : Lin} (Γ : ι → K.Sub (Unit ⊕ Unit)) : K.Sub (Unit ⊕ ι) := Lin.Sub.inter fun j => (Γ j).comap (.pull (Sum.map id fun _ => j))

theorem column_graph (a : ι → R) : column (fun j => (toOp R (a j)).graph) = line (Sum.elim 1 a) := by
  have g (c : R) : (toOp R c).graph = line (Sum.elim 1 fun _ => c) := Converse.graph_mulLeft
  ext x; simp [column, g, mem_line, Unique.forall_iff]

theorem rk_column (a : ι → R) : rk (line (Sum.elim 1 a) : (lin R).Sub (Unit ⊕ ι)) = 1 := by
  rw [← rk_exact .fst, show (line (Sum.elim 1 a) : (lin R).Sub (Unit ⊕ ι)).map .fst = ⊤ from top_unique fun x _ =>
    Lin.Sub.mem_map.2 ⟨_, Converse.mul_mem Converse.self_mem_line (x ()), by simp⟩, (bot_unique fun x m => ?_ : line (Sum.elim 1 a) ⊓ Lin.Sub.ker .fst = ⊥)]
  · simp
  obtain ⟨c, h⟩ := mem_line.1 m.1
  have z : x (.inl ()) = 0 := by simpa [funext_iff, Unique.forall_iff] using show x ∈ Lin.Sub.ker .fst from m.2
  simp [← h] at z; simp [funext_iff, ← h, z]

theorem mem_of_column {K : Lin} [Ranked K] (φ : Spec K (lin R)) {Γ : ι → K.Sub (Unit ⊕ Unit)} {a : ι → R} {X : K.Sub ι} (h : ∀ j, φ (Γ j) = (toOp R (a j)).graph)
    (r : rk (column Γ) = 1) (l : column Γ ≤ X.comap .snd) : a ∈ φ X := by
  have e : φ (column Γ) = line (Sum.elim 1 a) := eq_of_le_of_rk_le (column_graph a ▸ fun x m => Lin.Sub.mem_inter.2 fun j =>
    by dsimp only; rw [← h j]; exact φ.le_comap (X := column Γ) (fun _ m => Lin.Sub.mem_inter.1 m j) m) (by rw [rk_column, φ.rk_eq, r])
  simpa [e] using φ.le_comap l

theorem mem_limPoint {X : ∀ i, (lin (E i)).Sub ι} [HasLim X] {a : ∀ i, ι → E i} (t : ∀ j, Tight U (a · j)) (m : ∀ i, a i ∈ X i) :
    (fun j => Λ (a · j)) ∈ limPoint Λ (ulim U X) := by
  have _ j := hasLim_graph (t j).lies
  have l : HasLim fun i => column fun j => (toOp _ (a i j)).graph := by unfold column Lin.Sub.inter; infer_instance
  have e : column (fun j => ulim U fun i => (toOp _ (a i j)).graph) = ulim U fun i => column fun j => (toOp _ (a i j)).graph := by simp [column, Lin.Sub.inter]
  refine mem_of_column (limPoint Λ).toSpec (fun j => limPoint_graph Λ (t j)) ?_ ?_ <;> rw [e]
  · exact Maass.rk_ultralimit_eq (by simp [column_graph, rk_column])
  · rw [← Maass.ultralimit_comap]; exact Maass.ultralimit_mono₄ (.of_forall fun i => by simpa [column_graph] using m i)

theorem exists_isProj_of_idem [Fintype ι] {e : Matrix ι ι F} (int : 0 ≤ Mx.v e) (h : e * e = e) : ∃ X, IsProj X e :=
  ⟨⟨_, Mx.img e, Submodule.fg_range _, rfl⟩, int, fun x => ⟨x, rfl⟩, fun ⟨y, (m : e *ᵥ y = _)⟩ => by rw [← m, mulVec_mulVec, h]⟩

theorem exists_isProj_lim [Fintype ι] (X : ∀ i, (lin (E i)).Sub ι) [HasLim X] :
    ∃ e, Mx.Tight U e ∧ (∀ i, IsProj (X i) (e i)) ∧ IsProj (limPoint Λ (ulim U X)) (Mx.lim Λ e) := by
  classical
  obtain ⟨S, c, o⟩ := HasLim.exists_on X
  obtain ⟨e, lies, h⟩ := Family.choice_on c (fun i => exists_isProj (X i)) fun g f i e h => by
    simpa only [Converse.perm_eq, (on_iff_lies.1 (o i)).fixed f] using h.perm g
  have t : Mx.Tight U e := .of_v (s := 0) (.of_forall fun i => (h i).int) lies
  obtain ⟨Y, k⟩ := exists_isProj_of_idem (Mx.le_v_lim Λ (.of_forall fun i => (h i).int)) (by simp only [← Mx.lim_mul Λ t t, (h _).idem])
  refine ⟨e, t, h, ?_⟩
  rwa [← eq_of_le_of_rk_le (a := Y) (b := limPoint Λ (ulim U X))
    (fun x m => k.fix m ▸ mulVec_mem (fun j => mem_limPoint Λ (a := fun i => (e i · j)) (t · j) fun i => by simpa using! (h i).mem (Pi.single j 1)) x)]
  rw [k.rk_eq, Spec.rk_eq]
  exact (Maass.rk_ultralimit_eq (((t.tendsto_lenTo Λ 1).const_sub _).congr fun i => (h i).rk_eq.symm)).le

theorem tendsto_excess_reduction₂ (θ) (X Y : ∀ i, (lin (E i)).Sub ι) [HasLim X] [HasLim Y] :
    Tendsto (fun i => exc (red θ (X i)) (red θ (Y i))) U (𝓝 (exc (red θ (limPoint Λ (ulim U X))) (red θ (limPoint Λ (ulim U Y))))) := by
  have := Fintype.ofFinite ι
  obtain ⟨e, s, h, h'⟩ := exists_isProj_lim Λ X
  obtain ⟨f, t, k, k'⟩ := exists_isProj_lim Λ Y
  simp only [(h _).excess_reduction_eq_card_sub (k _)]
  rw [h'.excess_reduction_eq_card_sub k', ← Mx.lim_mul Λ t s, ← Mx.lim_sub Λ s (t.mul s)]
  exact (((s.sub (t.mul s)).tendsto_lenTo Λ θ).div_const _).const_sub _

theorem tendsto_dist_red (θ) (X Y : ∀ i, (lin (E i)).Sub ι) [HasLim X] [HasLim Y] :
    Tendsto (fun i => dist (red θ (X i)) (red θ (Y i))) U (𝓝 (dist (red θ (limPoint Λ (ulim U X))) (red θ (limPoint Λ (ulim U Y))))) := by
  simp only [dist_eq_excess_add_excess]; exact (tendsto_excess_reduction₂ ..).add (tendsto_excess_reduction₂ ..)

theorem exists_exact_lim {k : I → Lin} [∀ i, Tensor (k i)] {j : ∀ i, SitedFieldEmbedding (k i) (lin (E i))} (h : ∀ i, Exact (j i)) :
    ∃ J : SitedFieldEmbedding (FieldUltraproduct U k) (lin F), Exact J ∧ ∀ {ι : Type} [Finite ι] (X : ∀ i, (k i).Sub ι) [HasLim X], J (ulim U X) = limPoint Λ (ulim U fun i => j i (X i)) := by
  let x : Point (FieldUltraproduct U k) (lin F) := (limPoint Λ).comp (SitedFieldEmbedding.uprod U j).toPoint
  have val {ι : Type} [Finite ι] (X : ∀ i, (k i).Sub ι) [HasLim X] : x (ulim U X) = limPoint Λ (ulim U fun i => j i (X i)) := by simp [x]
  have exact θ {ι : Type} [Finite ι] (X Y : (FieldUltraproduct U k).Sub ι) : exc (red θ (x X)) (red θ (x Y)) = exc X Y := by
    obtain ⟨X, _, rfl⟩ := Maass.exists_ultralimit_eq X
    obtain ⟨Y, _, rfl⟩ := Maass.exists_ultralimit_eq Y
    rw [val, val]
    exact tendsto_nhds_unique (tendsto_excess_reduction₂ ..) (by simpa only [h _ θ] using Maass.tendsto_exc_ultralimit U X Y)
  refine ⟨x.toSitedFieldEmbedding fun ι _ X Y => ?_, fun θ _ _ => exact θ, val⟩
  have := ((exact 1 X Y).ge.trans ((red 1).excess_spec_le ..)).antisymm (x.toSpec.excess_spec_le X Y)
  rw [exc, exc, Spec.rk_eq] at this; linarith

theorem mem_linEmb {R' : Type} [OpField R'] (φ : R →ₒ R') {X : (lin R).Sub ι} {a} (m : a ∈ X) : (fun j => φ (a j)) ∈ linEmb φ X :=
  mem_of_column (linEmb φ).toSpec (fun j => linEmb_graph φ (a j)) (by rw [column_graph, rk_column]) (by simpa [column_graph])

end FormsAsCovers.Blur.Contact

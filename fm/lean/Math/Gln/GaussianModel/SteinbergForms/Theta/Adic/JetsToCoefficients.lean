import Gln.GaussianModel.SteinbergForms.Theta.Adic.MatrixConfigurations

noncomputable section
namespace SteinbergForms.Theta
open Filter Topology GaussianFoundations Maass Maass.Adic SteinbergRankThree SteinbergRankThree.Half Matrix
open scoped Kronecker

variable {K : Lin} [Tensor K] [Complete K] {α : Type} [Finite α] {S : Set Site} {Y : α → K.Sub Unit}

theorem Config.span_inf_le [IsRich K] {c : Config K (Option α)} {c' : Config K α} {P G M : K.Map Unit Unit} {N N' : K.Sub Unit} (s : S.Countable)
    (y : ∀ a, On S (Y a)) (d : Disjoint c.sites S) (d' : Disjoint c'.sites S) (e : Disjoint c.sites c'.sites) (p : (On c.sites).HasMap P)
    (g : (On c'.sites).HasMap G) (m : (On Sᶜ).HasMap M) (n : On c'.sites N) (n' : On c'.sites N') (ker : P.ker = c.ker none)
    (pres : ∀ a, c.ker (some a) ≤ M.preimage (c'.ker a)) (probe : G.preimage N ≤ (M - G * P).preimage N') : c.span Y ⊓ G.range ⊓ N ≤ c'.sol Y ⊔ N' := by
  have f := g.preimage n
  have x : On c.sitesᶜ (G.preimage (c'.sol Y ⊔ N')) := On.compl (Class.HasMap.preimage (On.inl g) ((On _).sup (c'.on_sol y) (On.inl n'))) (e.union_right d)
  set F := G.preimage N
  set X := G.preimage (c'.sol Y ⊔ N')
  have a : (c.comap some).sol Y ≤ M.preimage (c'.sol Y) := fun z h => Lin.Map.mem_preimage.2 (c'.mem_sol.2 fun a => Lin.Map.mem_preimage.1 <| by
    have k := preimage_pow (On.indep_compl (y a) m).symm
    rw [Lin.Sub.pow_unit] at k
    refine (sup_le (a := c.ker (some a)) (b := Y a) (c := M.preimage (c'.ker a ⊔ Y a)) ((pres a).trans (M.preimage_mono le_sup_left)) ((le_sup_left.trans k.ge).trans (M.preimage_mono le_sup_right))) ((c.comap some).sol_le Y a h))
  have b : (c.comap some).sol Y ⊓ F ≤ c.ker none ⊔ X ⊓ F := by
    have k := preimage_pow (On.indep_compl p x)
    rw [Lin.Sub.pow_unit, ker, sup_comm] at k
    rw [sup_inf_indep (On.indep_compl (c.on _) x) (On.indep (c.on _) f e), ← k]
    refine le_inf (fun z h => ?_) (inf_le_right.trans le_sup_right)
    simpa [X] using sub_mem (le_sup_left (b := N') (Lin.Map.mem_preimage.1 (a h.1))) (le_sup_right (a := c'.sol Y) (Lin.Map.mem_preimage.1 (probe h.2)))
  have o := On.compl f (e.union_left d'.symm)
  obtain ⟨C, -, k, i⟩ := rich_top.exists_isCompl_off (X := F) auxiliaryOperator_top (c.countable.union s) o
  have l : c.span Y ≤ X ⊓ F ⊔ C := ((off_of_disjoint d y).span_le ((On _).sup ((On _).inf x (On.compl f e)) (On.mono k (by simp)))).2 <| by
    have t := (On.indep_compl ((c.comap some).on_sol y) o).inf_sup (On.indep_compl ((c.comap some).on_sol y) k)
    rw [i.sup_eq_top, inf_top_eq] at t
    exact sup_le (t.le.trans ((sup_le_sup b inf_le_right).trans (sup_assoc ..).le)) le_sup_left
  have l : c.span Y ⊓ F ≤ X := by grw [l, sup_inf_assoc_of_le _ inf_le_right, i.symm.inf_eq_bot]; simp
  rw [inf_comm (c.span Y), ← image_of_indep (On.indep g (c.on_span y) d')]
  rintro _ ⟨h, k⟩
  obtain ⟨z, m, rfl⟩ := Lin.Map.mem_image.1 h
  exact Lin.Map.mem_preimage.1 (l ⟨m, Lin.Map.mem_preimage.2 k⟩)

variable [SteinbergRankThree.Datum] {σ : Scale} {ι κ μ μ' : σ → Type} [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (ι i)] [∀ i, DecidableEq (κ i)]

omit [∀ i, DecidableEq (ι i)] in
theorem Controls.fst {P : ∀ i, Matrix (μ i) (ι i) Cl} {B : ∀ i, Matrix (μ' i) (ι i × κ i) Cl} (h : Controls P fun i => .of fun (r : μ' i × κ i) u => B i r.1 (u, r.2)) :
    Controls (fun i => P i ⊗ₖ (1 : Matrix (κ i) _ _)) B := h.imp fun _ h => h.mono fun i h x ε p l r => by
  rw [mulVec, dotProduct, Fintype.sum_prod_type_right]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun v _ => h (x ⟨·, v⟩) ε p
    (fun s => by simpa [mulVec, dotProduct, Fintype.sum_prod_type, one_apply] using l (s, v)) (r, v)

omit [∀ i, DecidableEq (κ i)] in
theorem Controls.snd {P : ∀ i, Matrix (μ i) (κ i) Cl} {B : ∀ i, Matrix (μ' i) (ι i × κ i) Cl} (h : Controls P fun i => .of fun (r : μ' i × ι i) v => B i r.1 (r.2, v)) :
    Controls (fun i => (1 : Matrix (ι i) _ _) ⊗ₖ P i) B := h.imp fun _ h => h.mono fun i h x ε p l r => by
  rw [mulVec, dotProduct, Fintype.sum_prod_type]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun v _ => h (x ⟨v, ·⟩) ε p
    (fun s => by simpa [mulVec, dotProduct, Fintype.sum_prod_type, one_apply] using l (v, s)) (r, v)

omit [∀ i, DecidableEq (κ i)] in
theorem exists_columns {G : ∀ i, Matrix (κ i) (ι i) Cl} (g : Ordinary G) :
    ∃ (E : ∀ i, Matrix (ι i) (κ i) Cl) (U : ∀ i, Matrix (κ i) (ι i) Cl), Ordinary E ∧ Ordinary U ∧ ∀ᶠ i in σ.𝒰, G i * E i * U i = G i := by
  classical
  obtain ⟨𝕜, b, -, eq⟩ := g.eventually_lift.exists
  choose r e c indep l s using fun i => exists_select (NormedField.toAbsoluteValue 𝕜.field) (b i).col (Set.finite_range _)
  have j (i) : Fin (r i) ↪ κ i := (Function.Embedding.nonempty_of_card_le (by simpa using (indep i).fintype_card_le_finrank)).some
  have o : Ordinary fun i => Matrix.of fun u v => (c i v u : Cl) := .of_int 𝕜 fun i u v => ⟨(c i v u).2, l i v u⟩
  refine ⟨_, _, (Ordinary.one.submatrix (fun _ => id) e).mul (Ordinary.incl j).transpose, (Ordinary.incl j).mul o, eq.mono fun i eq => ?_⟩
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc _ (incl _ _), show (incl Cl (j i))ᵀ * incl Cl (j i) = 1 by ext; simp [incl, Matrix.mul_apply, Matrix.one_apply, eq_comm],
    ← Matrix.mul_assoc, eq]
  ext u v; simpa [Matrix.mul_apply, Matrix.one_apply, mul_comm] using congr(($(s i v) u : Cl)).symm

variable [AdicAction σ K] {R : Chart ι} {R' : Chart κ} (f : Full K R) (f' : Full K R')
include f

theorem Full.exists_square {P : ∀ i, Matrix (μ i) (ι i) Cl} (h : IsRows P) :
    ∃ a, Ordinary a ∧ Controls a P ∧ Controls P a ∧ rowKer P K R = (ordMap K R a).ker :=
  h.select.imp fun _ ⟨o, c, d⟩ => ⟨o, c, d, (d.rowKer_le.antisymm c.rowKer_le).trans (f.rowKer_square o)⟩

theorem Full.preimage_rowKer {P : ∀ i, Matrix (μ i) (ι i) Cl} (h : IsRows P) {G} (g : Ordinary G) :
    (ordMap K R G).preimage (rowKer P K R) = rowKer (fun i => P i * G i) K R := by
  obtain ⟨a, o, c, d, e⟩ := f.exists_square h
  rw [e, (d.mul G).rowKer_le.antisymm (c.mul G).rowKer_le, f.rowKer_square (o.mul g), ordMap_mul R o g]; ext; simp

include f'

theorem Full.exists_range {G : ∀ i, Matrix (κ i) (ι i) Cl} {N : ∀ i, Matrix (μ' i) (κ i) Cl} {P : ∀ i, Matrix (μ i) (ι i) Cl} {p : ℝ} (g : Ordinary G) (n : IsRows N)
    (h : IsRows P) (c : Controls (fun i => N i * G i) P) (z : rowKer P K R = ⊥) (t : Tendsto (fun i => (Fintype.card (ι i) / Fintype.card (κ i) : ℝ)) σ.𝒰 (𝓝 p)) :
    ∃ E : ∀ i, Matrix (ι i) (κ i) Cl, Ordinary E ∧ p ≤ exc (ordMap K R' fun i => HMul.hMul (G i) (E i)).range (rowKer N K R') := by
  obtain l | l := le_or_gt p 0
  · exact ⟨_, .zero, l.trans (exc_nonneg ..)⟩
  obtain ⟨E, U, e, u, eq⟩ := exists_columns g
  obtain ⟨a, o, d, -, k⟩ := f'.exists_square n
  have one := f.rk_rowKer h
  have le := ordRank_mul_le (a := fun i => a i * (G i * E i)) f.nonempty (by simpa only [inv_div] using t.inv₀ l.ne') (o.mul (g.mul e)) u
  rw [ordRank_congr (b := fun i => a i * G i) (eq.mono fun _ h => by rw [Matrix.mul_assoc, h]), le_inv_mul_iff₀ l] at le
  rw [z, rk_bot] at one
  refine ⟨E, e, le_trans (by nlinarith [((d.mul G).trans c).ordRank_le]) (le.trans_eq ?_)⟩
  rw [← rk_ordMap_of_one f'.one (o.mul (g.mul e)), ordMap_mul R' o (g.mul e), k, ← Lin.Map.rk_image]; congr 1; ext; simp

theorem Full.exchange [IsRich K] (s : S.Countable) (y : ∀ a, On S (Y a)) (d : Disjoint ↑R.sites S) (d' : Disjoint ↑R'.sites S) (e : Disjoint R.sites R'.sites)
    {P : Option α → ∀ i, Matrix (μ i) (ι i) Cl} {Q : α → ∀ i, Matrix (μ' i) (κ i) Cl} {N N' : ∀ i, Matrix (μ' i) (κ i) Cl} {T : ∀ i, Matrix (ι i) (ι i) Cl}
    {G : ∀ i, Matrix (κ i) (κ i) Cl} {M : ∀ i, Matrix (ι i × κ i) (ι i × κ i) Cl} (p : ∀ a, IsRows (P (some a))) (q : ∀ a, IsRows (Q a)) (n : IsRows N) (n' : IsRows N')
    (t : Ordinary T) (g : Ordinary G) (m : Ordinary M) (ker : rowKer T K R = rowKer (P none) K R)
    (pres : ∀ a, Controls (P (some a)) fun i => .of fun (r : (ι i × μ' i) × κ i) u => ∑ v, Q a i r.1.2 v * M i (r.1.1, v) (u, r.2))
    (probe : Controls (fun i => N i * G i) fun i => .of fun (r : (ι i × μ' i) × ι i) u => ∑ v, N' i r.1.2 v * (M i (r.1.1, v) (r.2, u) - T i r.1.1 r.2 * G i v u)) :
    (Config.ofRows K R P).span Y ⊓ (ordMap K R' G).range ⊓ rowKer N K R' ≤ (Config.ofRows K R' Q).sol Y ⊔ rowKer N' K R' := by
  have F := f.tens f' e
  have entry {i : σ} (Q : Matrix (μ' i) (κ i) Cl) (M : Matrix (ι i × κ i) (ι i × κ i) Cl) (r u) :
    ((1 : Matrix (ι i) (ι i) Cl) ⊗ₖ Q * M) r u = ∑ v, Q r.2 v * M (r.1, v) u := by simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  have key {Q : ∀ i, Matrix (μ' i) (κ i) Cl} (q : IsRows Q) {M} (m : Ordinary M) :
      rowKer (fun i => ((1 : Matrix (ι i) (ι i) Cl) ⊗ₖ Q i) * M i) K (R.tens R' e) ≤ (ordMap K (R.tens R' e) M).preimage (rowKer Q K R') := by
    obtain ⟨a, o, -, c, k⟩ := f'.exists_square q
    rw [k, ← ordMap_one_kronecker f.one e o, ← F.rowKer_square (Ordinary.one.kronecker o), F.preimage_rowKer (isRows_square (Ordinary.one.kronecker o)) m]
    refine (Controls.mul (.snd (c.trans (.of_rows (.of_forall fun i r => ?_)))) M).rowKer_le
    by_cases h : r.1.1 = r.2; exacts [.inr ⟨r.1.2, by ext; simp [h, Matrix.one_apply]⟩, .inl (by ext; simp [h])]
  refine Config.span_inf_le (P := ordMap K R T) (M := ordMap K (R.tens R' e) M) s y d d' (Finset.disjoint_coe.2 e) (on_ordMap ..) (on_ordMap ..)
    (On.compl (on_ordMap ..) (by simpa using ⟨d.symm, d'.symm⟩)) (on_rowKer ..) (on_rowKer ..) ((f.rowKer_square t).symm.trans ker) (fun a => ?_) ?_
  · obtain ⟨b, o, c, -, k⟩ := f.exists_square (p a)
    rw [Config.ofRows_ker, k, ← ordMap_kronecker_one f'.one e o, ← F.rowKer_square (o.kronecker .one)]
    refine (Controls.fst (c.trans ?_)).rowKer_le.trans (key (q a) m)
    simpa only [entry] using pres a
  obtain ⟨b, o, c, -, k⟩ := f'.exists_square n
  rw [k, ← f'.rowKer_square o, f'.preimage_rowKer (isRows_square o) g, f'.rowKer_square (o.mul g), ← ordMap_one_kronecker f.one e (o.mul g),
    ← F.rowKer_square (Ordinary.one.kronecker (o.mul g)), ← commute_ordMap R R' e, ← ordMap_kronecker R R' e t g, ← ordMap_sub _ m (t.kronecker g)]
  refine (Controls.snd ((c.mul G).trans ?_)).rowKer_le.trans (key n' (m.sub (t.kronecker g)))
  simp only [entry]; exact probe

end SteinbergForms.Theta

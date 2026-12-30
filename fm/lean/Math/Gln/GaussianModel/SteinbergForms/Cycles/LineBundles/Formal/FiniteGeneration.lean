import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.Formal.MatrixLengths
import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.Formal.Koszul

noncomputable section
namespace SteinbergForms.Twigs.Base
open GaussianFoundations GaussianFoundations.Galois Maass Set Equiv Filter Topology Line
open GaussianFoundations.Laurent (Op)
open scoped Matrix Pointwise

variable {K : Lin} [Tensor K] [Complete K] [IsRich K] {G : DimGroup} {ι a b : Type} [Fintype ι] [DecidableEq ι] [Fintype a] [Fintype b] {B : Base K G ι}
  {X : Gen K} {w : ι → Width} {U : Set Site} {E : B.Line} {ε : ℝ} {n : ℕ} {u : Op K}

theorem exists_untwist (e : E.ok) (w : E.width ≤ 0) (c : U.Countable) (d : Disjoint U E.sites) :
    ∃ v : (Op K)ˣ, On Uᶜ v.1.graph ∧ ∀ L : B.Line, L.sites ⊆ U → ∀ {N : B.Line} {x}, x ∈ N.Hom (L * E) → v * x ∈ N.Hom L := by
  obtain ⟨_, m, v, rfl⟩ := exists_unit e one_ok₂ w
  obtain ⟨g, f, -, o⟩ := exists_move (x := Empty.elim) c E.countable d nofun fun _ : Unit => v.1
  refine ⟨moveUnit g v, o (), fun L s N x k => (eq_or_ne x 0).elim (by simp +contextual) fun z => comp_mem ?_ k⟩
  simpa [Line.smul_eq f, mul_comm] using twist_mem (Line.smul_mem g m) (k.2 z).2.1 (by simpa [Line.smul_eq f] using d.symm.mono_right s) (On.mono (o ()) (by simpa))

theorem length_twist_le {L : b → B.Line} {f : Matrix a b (Op K)} (e : E.ok) (w : E.width ≤ 0) (c : U.Countable) (d : Disjoint U E.sites) (s : ∀ j, (L j).sites ⊆ U)
    (o : ∀ p q, On U (f p q).graph) : length (L · * E) f ≤ length L f :=
  have ⟨v, q, h⟩ := exists_untwist e w c d
  le_of_tendsto_of_tendsto' (tendsto_length ..) (tendsto_length ..) fun n => by
    classical
    obtain ⟨b, l⟩ := (bdd_image L f n).image (.diagonal fun _ => v⁻¹.1)
    exact (b.subset (S := (f *ᵥ ·) '' secs (L · * E)) (image_subset_iff.2 fun x m => ⟨_, ⟨(v * x ·), fun j => h _ (s j) (m j), rfl⟩, funext fun i => by
      dsimp only; rw [Matrix.mulVec_diagonal]; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, (commute (o i _) q).left_comm]⟩)).2.trans l

theorem exists_spans (f : Matrix a b (Op K)) (n m) (c : U.Countable) : ∃ X, IsStar B.twigs X (root n) ∧ Disjoint U X.sites ∧ ∃ (r : ℕ) (h : Matrix b (Fin r) (Op K)),
    f * h = 0 ∧ IsMap 1 (fun _ => B.line X (root n)) h ∧ Fintype.card b * widthVolume G (root n : ι → _) ≤ B.len n f + B.len m h := by
  obtain ⟨X, x, o, r, h, z, i, l⟩ := B.spans f n m
  obtain ⟨W, s, cw, o⟩ := On.exists_countable_family fun p : a × b => o p.1 p.2
  obtain ⟨g, e, j⟩ := exists_perm_disjoint cw X.countable (c.mono sdiff_subset) disjoint_sdiff_left
  have k := (disjoint_image_iff g.injective).2 (subset_compl_iff_disjoint_right.1 s)
  rw [Site.image_of_fix e] at k
  exact ⟨_, x.smul g, by rw [Gen.sites_smul]; sites, r, h.map (g • ·),
    Matrix.ext fun p q => by simpa [Matrix.mul_apply, Finset.smul_sum, smul_op (o (p, _)) e] using congr(g • $z p q),
    fun p q => (hom_line (x.smul g).pos).ge ((smul_mem_cl g).2 ((x.subset_iff (S := {_})).2 (i p q) rfl)), by rwa [Length.smul]⟩

theorem exists_kernel (L : b → B.Line) (f : Matrix a b (Op K)) (p : 0 < ε) : ∃ (r : ℕ) (E : B.Line) (h : Matrix b (Fin r) (Op K)),
    (E.ok ∧ 0 ≤ E.width) ∧ IsMap (fun _ => E) L h ∧ f * h = 0 ∧ ∑ j, (L j).vol ≤ length L f + length (fun _ => E) h + ε := by
  classical
  obtain ⟨U, c, s, o⟩ := Site.exists_large ((eventually_all.2 fun j => Site.eventually_subset (L j).countable).and
    (eventually_all.2 fun p => eventually_all.2 fun q => eventually_on (f p q).graph))
  obtain ⟨n, big⟩ := ((((show Continuous fun v : ι → Width => ∑ j, (if (L j).ok then 1 else 0) * vol G ((L j).width + -(v + v)) by fun_prop).tendsto' 0
    (∑ j, (L j).vol) (by simp [Line.vol])).comp tendsto_root).eventually_const_lt (sub_lt_self _ (half_pos p))).exists
  obtain ⟨N, ok, wn, dn⟩ := B.exists_line (-(root n + root n)) c
  obtain ⟨κ, _, g, mg, -, lg⟩ := exists_sections (n := n) (L := (L · * N)) (f := (1 : Matrix b b _)) (big.trans_le (by
    simp only [lenOn, Matrix.one_mulVec, image_id', size_sections_eq_sum_mass, Function.comp, ← wn]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases o : (L j).ok <;> by_cases p : 0 ≤ (L j).width + N.width <;> simp [mass, wellFormed_mul_iff, o, p, ok, dn.mono_left (s j), vol_of_not]
    rw [vol, vol_eq p, widthVolume, widthVolume]; gcongr with k
    exacts [fun k _ => G.vol_nonneg (p k), p k, le_add_of_nonneg_left (root_pos n k).le])) countable_empty (by simp) (by simp)
  have small : B.len n (f * g) ≤ length L f := by
    obtain ⟨Y, y, wy, dy⟩ := B.exists_line (root n) (c.union N.countable)
    refine ((bdd_image ..).le ((cols_mul f g).trans_subset (image_mono (range_subset_iff.2 fun q j => mg j q)))).trans
      ((lenOn_le y wy (fun j => by rw [sites_mul]; sites [s j]) fun p q => by sites [o p q]).trans ?_)
    simpa only [mul_assoc] using length_twist_le (E := N * Y) ⟨ok, y, by sites⟩ (by simpa [wn, wy] using! fun j : ι => (root_pos n j).le) c (by rw [sites_mul]; sites) s o
  obtain ⟨m, le, near⟩ := ((eventually_ge_atTop n).and (((tendsto_volume_root_add (G := G) (root n : ι → _)).const_mul (Fintype.card κ : ℝ)).eventually_lt_const
    (lt_add_of_pos_right _ (half_pos p)))).exists
  obtain ⟨V, cv, og⟩ := exists_on_family fun p : b × κ => (g p.1 p.2).graph
  obtain ⟨X, x, dx, r, h, z, mh, lh⟩ := B.exists_spans (f * g) n m ((c.union N.countable).union cv)
  have k := (size_sections_eq_sum_mass (fun _ : κ => B.line X (root n)) m).1.kernel (B := cols h) (range_subset_iff.2 fun q j => mh j q) g
  grw [← cols_mul, Length.size_cols, Length.size_cols, (size_sections_eq_sum_mass ..).2, ← lenOn, ← le_lenOn x.pos rfl fun p q => by rw [sites_line]; sites [og (p, q)]] at k
  obtain ⟨W, cw, oh⟩ := exists_on_family fun p : b × Fin r => ((g * h) p.1 p.2).graph
  obtain ⟨Y, y, wy, dy⟩ := B.exists_line (root m) (((c.union N.countable).union X.countable).union cw)
  have m₂ := ((mg.twist (E := B.line X _) x.pos (fun j => by rw [sites_line, sites_mul]; sites [s j]) fun p q => by rw [sites_line]; sites [og (p, q)]).mul mh).twist y
    (fun j => by simp only [sites_mul, sites_line]; sites [s j]) fun p q => by sites [oh (p, q)]
  obtain ⟨v, ov, down⟩ := exists_untwist (E := N * B.line X (root n) * Y) ⟨⟨ok, x.pos, by rw [sites_line]; sites⟩, y, by rw [sites_mul, sites_line]; sites⟩
    (fun j k => by have : root m j k ≤ root n j k := Nat.one_div_le_one_div le; simpa [wn, wy]) c (by simp only [sites_mul, sites_line]; sites)
  refine ⟨r, Y, (g * h).map (v * ·), ⟨y, wy ▸ fun j => (root_pos m j).le⟩, fun j q => down _ (s j) (by simpa only [mul_assoc] using m₂ j q), Matrix.ext fun i q => ?_, ?_⟩
  · rw [Matrix.mul_assoc] at z
    simpa [Matrix.mul_apply (M := f), Finset.mul_sum, (commute (o i _) ov).left_comm, -Units.mul_right_eq_zero] using congr(v.1 * $z i q)
  grw [← length_left (h := (g * h).map _) (.diagonal fun _ => v⁻¹.1), show (Matrix.diagonal fun _ : b => v⁻¹.1) * (g * h).map (v.1 * ·) = g * h by ext1; simp,
    length_root y wy fun p q => by sites [oh (p, q)]]
  simp [mass, x.pos, x.nonneg] at k lg; linarith

theorem length_row {y : b → Op K} (x : IsStar B.twigs X w) (m : ∀ q, y q ∈ X.ops) (l : widthVolume G (root n + w) ≤ B.len n (row y)) (e : E.ok) (le : root n ≤ E.width)
    (o : ∀ q, On E.sitesᶜ (u * y q).graph) (i : IsUnit u) : length (fun _ => E) (row (u * y ·)) = vol G (w + E.width) := by
  obtain ⟨U, c, ou⟩ := exists_on u.graph
  obtain ⟨Q, q, dq⟩ := B.exists_star (sub_nonneg.2 le) (X.countable.union c)
  obtain ⟨Y, ok, wy, dy⟩ := B.exists_line (root n) ((X.countable.union c).union Q.countable)
  have p := q.mul x (by sites)
  have on (k) : On (U ∪ X.sites) (u * y k).graph := op_mul (On.inl ou) (On.inr (X.on (m k)))
  have eq (r) := lenOn_congr (n := r) (E' := B.line Q (E.width - root n) * Y) (f := row (u * y ·)) e ⟨q.pos, ok, by rw [sites_line]; sites⟩ (by simp [wy]) fun _ k =>
    On.mono (On.inter (o k) (on k)) (by rw [sites_mul, sites_line]; sites)
  rw [length, funext eq, ← length,
    length_twist (L := fun _ => B.line Q _) (f := row (u * y ·)) ok wy (fun _ => by rw [sites_line]; sites) (fun _ k => On.mono (on k) (by sites))
      fun _ => ⟨q.pos, q.nonneg⟩, lenOn_line fun _ => q,
    show w + E.width = root n + (E.width - root n + w) by abel, vol, vol_eq (add_nonneg (fun j => (root_pos n j).le) p.nonneg), ← p.size, ← Length.size_smul _ i (p.bdd n)]
  have comm {s} (k) (h : s ∈ Q.ops) := (commute (Q.on h) (y := y k) (by sites [X.on (m k)])).eq
  refine Length.size_congr (image_subset_iff.2 (iUnion_subset fun k => image_subset_iff.2 fun s h =>
    Length.subset_cl ⟨_, ⟨by sites, mul_mem_mul h (m k)⟩, by simp [comm k h, mul_assoc]⟩)) ?_
  rintro v ⟨_, ⟨-, s, h, z, k, rfl⟩, e⟩
  refine Length.cl_mono ?_ (Length.image_cl (row fun _ : Unit => u * s) (x.subset_cl m l) ⟨fun _ => z, k, by ext1; simp [Matrix.mulVec, ← e, mul_assoc]⟩)
  exact image_subset_iff.2 fun _ ⟨k, e⟩ => ⟨_, mem_iUnion.2 ⟨k, s, h, rfl⟩, by ext1; simp [Matrix.mulVec, ← e, comm k h, mul_assoc]⟩

end SteinbergForms.Twigs.Base

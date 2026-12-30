import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.Formal.DiagonalLimits
import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.Formal.RegularSections
import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.Formal.Symmetry

noncomputable section
namespace SteinbergForms.Twigs.Base
open GaussianFoundations GaussianFoundations.Galois Maass Set Filter Topology Line
open GaussianFoundations.Laurent (Op)
open scoped Matrix

variable {K : Lin} [Tensor K] [Complete K] [IsRich K] {G : DimGroup} {ι a b : Type} [Fintype ι] [DecidableEq ι] [Fintype a] [Fintype b] (B : Base K G ι)
  {X : Gen K} {w : ι → Width} {n : ℕ}

theorem lenOn_gens {κ : b → Type} [∀ j, Fintype (κ j)] {X : b → Gen K} {w : b → ι → Width} {y : ∀ j, κ j → Op K} (x : ∀ j, IsStar B.twigs (X j) (w j))
    (m : ∀ j q, y j q ∈ (X j).ops) (l : ∀ j, widthVolume G (root n + w j) ≤ B.len n (row (y j))) (f : Matrix a b (Op K)) :
    lenOn n (fun j => B.line (X j) (w j)) f = B.len n (.of fun p (q : Σ j, κ j) => f p q.1 * y q.1 q.2) := by
  rw [lenOn_eq (S := (range <| y ·)) (fun j => hom_line (x j).pos ▸ range_subset_iff.2 (subset_cl <| m j ·))
    fun j => (ones_subset (hom_line (x j).pos).le n).trans (Length.cl_subset ((x j).subset_cl (m j) (l j))), ← Length.size_cols]
  simp only [axes, image_iUnion, ← range_comp, cols, range_sigma_eq_iUnion_range]; congr! 4; ext : 2; simp

theorem tendsto_len {κ : ℕ → Type} [∀ m, Fintype (κ m)] {f : Matrix a b (Op K)} {y : ∀ m, κ m → Op K} (s : IsStar B.twigs X (root n))
    (o : ∀ p q, On X.sitesᶜ (f p q).graph) (k : ∀ m q, y m q ∈ X.ops) (l : ∀ᶠ m in atTop, widthVolume G (root m + root n : ι → _) ≤ B.len m (row (y m))) :
    Tendsto (fun m => B.len m (twist f (y m))) atTop (𝓝 (B.len n f)) :=
  (tendsto_root_len (E := B.line X _) s.pos rfl (by simpa)).congr' <| l.mono fun m l => (B.lenOn_gens (fun _ => s) (fun _ => k m) (fun _ => l) f).trans <| by
    simp only [← Length.size_cols (ℓ := B.len m)]; congr 1; ext; simp [cols, twist]

theorem exists_gens {δ : ι × Fin 2 → ℝ} (x : IsStar B.twigs X w) (p : ∀ s, 0 < δ s) : ∃ (r : ℕ) (y : Fin r → Op K), (∀ k, y k ∈ X.ops) ∧ ∀ (E : B.Line) u,
    E.ok → δ ≤ B.lines.width E → (∀ q, On E.sitesᶜ (u * y q).graph) → IsUnit u → length (fun _ => E) (row (u * y ·)) = vol G (w + E.width) := by
  obtain ⟨n, le⟩ := (eventually_all.2 fun s => tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const (p s)).exists
  obtain ⟨κ, _, y, m, l⟩ := B.vols_le n x
  exact ⟨_, y ∘ (Fintype.equivFin κ).symm, fun _ => m _, fun E u e k => length_row x (fun _ => m _)
    (l.trans ((B.len n).le_of_cols (range_subset_iff.2 fun q => ⟨Fintype.equivFin κ q, by simp⟩))) e fun j i => (le (j, i)).trans (k _)⟩

theorem exists_sum {δ : ι × Fin 2 → ℝ} (x : IsStar B.twigs X w) (p : ∀ s, 0 < δ s) : ∃ (r : ℕ) (y : Fin r → Op K), (∀ k, y k ∈ X.ops) ∧
    ∀ E, (B.line X w * E).ok → δ ≤ B.lines.width E → length (fun _ => E) (row y) = vol G (w + E.width) ∧
      ∀ f ∈ Line.Hom 1 (B.line X w * E), ∃ z : Fin r → Op K, (∀ k, z k ∈ Line.Hom 1 E) ∧ ∑ k, y k * z k = f := by
  obtain ⟨r, y, m, h⟩ := B.exists_gens x p
  replace h (E) (e : (B.line X w * E).ok) (l : δ ≤ B.lines.width E) : length (fun _ => E) (row y) = vol G (w + E.width) := by
    simpa using h E 1 e.2.1 l (fun q => by simpa using On.compl (X.on (m q)) (sites_line (B := B) ▸ e.2.2.symm)) isUnit_one
  refine ⟨r, y, m, fun E e l => ⟨h E e l, fun f k => ?_⟩⟩
  obtain ⟨U, c, o⟩ := exists_on f.graph
  refine (exists_lift (L := fun _ => E) (g := row y) (f := row fun _ => f) ((B.line X w * E).countable.union c) fun D ok p d => ?_).imp fun _ h => ⟨h.1, congrFun h.2 ()⟩
  have all : (B.line X w * (E * D)).ok := mul_assoc _ E D ▸ ⟨e, ok, by sites⟩
  rw [h _ all (l.trans fun s => le_add_of_nonneg_right (p s.1 s.2).le)]
  refine (length_le (M := fun _ => B.line X w * (E * D)) (fun _ => Sum.rec (fun q => ?_) fun _ => ?_) fun _ => le_rfl).trans
    (mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ => by positivity) (rk_le_one _))
  · simpa using twist_mem ((hom_line x.pos).ge (subset_cl (m q))) all.2.1 (by simpa using all.2.2) (On.compl (X.on (m q)) (sites_line (B := B) ▸ all.2.2.symm))
  simpa [mul_assoc] using twist_mem k ok (by rw [sites_one]; sites) (by sites)

set_option maxHeartbeats 600000 in
def forms : B.Forms where
  toLines := B.lines
  len := length
  len_left _ _ := length_left _
  len_right h _ := length_right h
  len_blocks _ _ _ := length_blocks ..
  len_smul g _ := length_smul g
  len_const _ c o s _ := length_const c o s
  len_le {_ _ _ _ _ _ w f} h l := image_eq f ▸ length_le (w := fun j k => w (j, k)) h fun i j k => l i (j, k)
  le_len {_ _ _ _ _ _ w f} h l := image_eq f ▸ le_length (w := fun j k => w (j, k)) h fun i j k => l i (j, k)
  exists_regular L h p := (exists_sequence (B := B) L h fun i j k => p i (j, k)).imp fun _ => .imp fun _ h =>
    ⟨h.1, h.2.1, fun s E e p d => by simpa only [vol, Pi.add_def, Finset.sum_apply] using! h.2.2 s E e (fun j k => p (j, k)) d⟩
  exists_kernel {_ _ _ _ L _ f} l _ _ p := have ⟨r, E, h, e, m, z, k⟩ := exists_kernel L f p
    ⟨r, E, h, e.1, m, z, k.trans_eq' (Finset.sum_congr rfl fun j _ => ite_eq_left (l j))⟩
  exists_limit := exists_limit
  exists_lift {_ _ _ _ _ _ L _ g f _} _ _ u h := by
    classical
    choose z m e using fun k => exists_lift (B := B) (L := L) (g := g) (f := .of fun p _ => f p k) u fun E e p d => le_trans
      (le_of_tendsto_of_tendsto' (tendsto_length ..) (tendsto_length ..) fun n => ((bdd_image ..).subset (image_subset_iff.2 fun v m =>
        ⟨Sum.elim (v ∘ .inl) fun q => if q = k then v (.inr ()) else 0, Sum.rec (m <| .inl ·) fun q => by dsimp; split; exacts [m (.inr ()), zero_mem _],
          by ext1; simp [Matrix.mulVec, dotProduct]⟩)).2) (h E e (fun s => p s.1 s.2) d)
    exact ⟨.of fun j k => z k j, fun j k => m k j, Matrix.ext fun p k => congrFun (e k) p⟩
  exists_onto {L _} l w p := by
    obtain ⟨X, u, x, -, i, -⟩ := Line.exists_star (L := L) l (fun j k => w (j, k)) countable_empty (by simp)
    obtain ⟨r, y, m, h⟩ := B.exists_gens x p
    exact ⟨r, _, fun k => comp_mem i.1 ((hom_line x.pos).ge (subset_cl (m k))), fun E e l o => (h E u e.1 l o u.isUnit).trans (congrArg (vol G) (add_comm ..))⟩
  exists_factor {E L f} e p w m := by
    obtain ⟨X, u, x, d, i, o⟩ := Line.exists_star (L := L) e.2.1 (fun j k => w (j, k)) (Line.countable E) e.2.2
    obtain ⟨r, y, k, h⟩ := B.exists_sum x p
    obtain ⟨z, n, s⟩ := (h E ⟨x.pos, e.1, by simpa using d.symm⟩ le_rfl).2 _
      (comp_mem (i.twist e.1 (by simp [d.symm, e.2.2.symm]) o).2 (mul_comm (G := B.Line) E L ▸ m))
    exact ⟨r, (u * y ·), z, fun q => ⟨comp_mem i.1 ((hom_line x.pos).ge (subset_cl (k q))), op_mul o (On.compl (X.on (k q)) d), n q⟩,
      by simp [mul_assoc, ← Finset.mul_sum, s]⟩
  line := B.line
  const_eq := rfl
  line_one := line_one
  line_mul x y := line_mul x.pos y.pos
  sites_line _ _ := sites_line
  width_line _ _ := rfl
  isLine := IsStar.pos
  mem_hom x y := (mem_line x.pos y.pos).trans (.trans (forall_mem_image (p := (· ∈ B.cl _))).symm y.subset_iff)
  len_line {_ _ _ _ _ _ X _ w _ f _} y o h := (congrArg (length · f) (funext fun j => line_mul (h j).1.pos y.pos (h j).2.1)).trans <|
    (length_twist (L := fun j => B.line (X j) (w j)) y.pos rfl (fun j => by simpa using (h j).2.1.symm) (by simpa) fun j => ⟨(h j).1.pos, (h j).1.nonneg⟩).trans
      (B.lenOn_gens (h · |>.1) (h · |>.2.2.1) (h · |>.2.2.2) f)
  spans {_ _ _ _ L} f l _ p := have ⟨r, E, h, e, m, z, k⟩ := exists_kernel L f p
    ⟨r, E, h, e.1, m, z, k.trans_eq' (Finset.sum_congr rfl fun j _ => ite_eq_left (l j))⟩
  exists_sum := B.exists_sum
  act := IsSymmetry.act
  act_id _ L := by
    rintro rfl
    have (x : Op K) : push (.id K) x = x := Op.graph_inj.1 (graph_push _)
    have e (X) : Gen.map (.id K) X = X := Gen.ext rfl (by simp [this])
    exact Line.ext (Prod.ext (e _) (e _)) rfl rfl
  act_comp {_ σ τ} _ _ _ L := by
    rintro rfl
    have (x : Op K) : push (σ.comp τ) x = push σ (push τ x) := Op.graph_inj.1 (by simp)
    have e (X) : Gen.map (σ.comp τ) X = Gen.map σ (Gen.map τ X) := Gen.ext rfl (by simp [this, image_image])
    exact Line.ext (Prod.ext (e _) (e _)) rfl rfl
  act_spec _ _ := ⟨id, rfl, rfl, fun g => Line.ext (Prod.ext (Gen.map_smul g) (Gen.map_smul g)) rfl rfl⟩
  act_hom {τ} h _ _ _ m := ⟨h.maps m.1, fun n => m.2 (ne_zero_of_map (f := push τ) n)⟩

theorem nonempty_forms : Nonempty B.Forms := ⟨B.forms⟩

end SteinbergForms.Twigs.Base

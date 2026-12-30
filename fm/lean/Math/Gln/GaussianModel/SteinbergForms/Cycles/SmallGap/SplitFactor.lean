import Gln.GaussianModel.SteinbergForms.Cycles.SmallGap.Cone

noncomputable section
namespace SteinbergForms.Cycle.Small
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter
open GaussianFoundations.Laurent (Op)
open SteinbergForms.Twigs (mat mat_mul mat_apply op_mul op_sum op_one op_zero op_sub op_add op_neg)
open Lin.Map (mem_image mem_preimage image_le_iff)
variable {K Ω : Lin} [Tensor K] [Complete K] [Tensor Ω] [Complete Ω] {G : DimGroup} {P ι α β : Type} [MulAction G P] [Fintype ι] [Fintype α] [Fintype β]
  {S : Variety Ω G P} {F : S.Ground} {𝒜 : FormsOn K ι F} {A U V : Set Site} {E E' : 𝒜.Line}
set_option linter.unusedSectionVars false
variable [DecidableEq α] {a : ℕ} {x : ι × Fin 2 → ℝ} {η w w' : ℝ} {Y : Pre 𝒜 α} {r e : Op K}
open Matrix (diagonal)

theorem Cuts.splits (k : Cuts e (1 : 𝒜.Line) V) (i : e * e = e) : Splits 𝒜 e.ker (fun _ : Unit => e.ker) V w :=
  ⟨k.countable, fun _ => Twigs.ker_mem k.on, by simp, fun {L y} _ _ m o => ⟨fun _ => y * (1 - e), fun _ => ⟨𝒜.comp_mem m (sub_mem (𝒜.one_mem_iff.2 𝒜.isLine_one) k.mem),
    range_mul_le (Twigs.ker_mem k.on) o (Op.range_one_sub i).le⟩, fun v m => by simp [Op.mem_ker.1 m]⟩⟩

namespace Pre

theorem HomologyLe.mul_const (h : Y.HomologyLe a x η) (y : Y.Valid U) (k : Cuts e (1 : 𝒜.Line) V) (c : 𝒜.const e.graph) (d : Disjoint U V) : (Y.mul e 1).HomologyLe a x (‖e‖ * η) := by
  obtain ⟨E, l, rfl, o⟩ := 𝒜.exists_apart x (y.mul k d).countable
  refine ((y.mul k d).le l o).mono (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (h y l (by sites) rfl) (Op.rk_range (x := e) ▸ rk_nonneg _)))
  have t {f} (m : Maps U Y.line Y.line' f) := 𝒜.len_const (U := U ∪ 𝒜.sites E) (m.twist (y.line · |>.2) (y.line' · |>.2) l (by sites)).isMap c (by sites [k.on])
    (fun i => (𝒜.sites_mul ..).trans_subset (Set.union_subset_union_left _ (y.line i).2)) (fun i => (𝒜.sites_mul ..).trans_subset (Set.union_subset_union_left _ (y.line' i).2))
    fun i j => On.inl (m i j).2
  have comm (a i) := (Twigs.commute (y.q a i).2 (On.mono k.on d.subset_compl_left)).eq
  rw [Pre.h, Pre.h, mul_sub, mul_sub, ← t (y.diag a), ← t (Maps.mul (y.diag _) (y.d _)), ← t (Maps.mul (y.diag _) (y.d _))]
  refine congrArg₂ _ (congrArg₂ _ (congrArg _ ?_) (congrArg _ ?_)) (congrArg _ ?_) <;> ext1 i j <;> simp [Matrix.diagonal_apply, comm, mul_assoc]

variable [Fact 𝒜.Tied] [IsRich Ω]

theorem Shows.exists_lifts {n} {u : Fin n → _} {C : Colours 𝒜 A u} {R c p} {L L' L'' : α → 𝒜.Line} {q q' d} (s : Shows C R ⟨L, L', q, d⟩ E w) (s' : Shows C R ⟨L, L'', q', d⟩ E w)
    (t : ∀ j, C.IsFormOfColour R c (𝒜.sites (L j * E)) p) (into : ∀ a j, p.range ≤ (q' a j).ker) (kills : ∀ a j, (q' a j).ker ≤ (q a j * (C.x c - p)).ker)
    (comm : ∀ a i j, Commute (d a i j) (C.x c - p)) : ∃ f, (∀ a, Lifts (C.cube R (L · * E)) (rels C R ⟨L, L'', q', d⟩ E a) (rels C R ⟨L, L', q, d⟩ E a) c f) ∧
      ∀ v x, c ∉ v → x ∈ C.cube R (L · * E) v → ∀ a, δ C R ⟨L, L'', q', d⟩ E a (f x) = f (δ C R ⟨L, L'', q', d⟩ E a x) := by
  have b (a) : C.Base R (L · * E) (L · * E) (d a) := s.d a
  choose f lifts eq using fun a => Colours.Base.exists_lifts (L := (L · * E)) (f := diagonal (q' a)) (g := diagonal (q a)) (s'.q a) (s.q a) t
    (fun v => by rw [mat_diagonal]; exact funext fun j => Op.mem_ker.1 (into a j (x := fun _ => p (v j)) (Op.mem_range.2 ⟨v j, rfl⟩)))
    fun v e => by rw [mat_diagonal] at e ⊢; exact funext fun j => (Op.mem_ker.1 (kills a j (x := fun _ => v j) (Op.mem_ker.2 (congrFun e j))) :)
  have same (a) {s x} (i : c ∉ s) (m : x ∈ C.cube R (L · * E) s) : f 0 x = f a x := by
    obtain ⟨v, rfl⟩ := Colours.mem_cube.1 m; exact (eq 0 s i v).trans (eq a s i v).symm
  refine ⟨f 0, fun a => ?_, fun v x i m a => ?_⟩
  · constructor <;> intro s x i m <;> rw [same a i m]; exacts [(lifts a).mem i m, (lifts a).sub i m, (lifts a).kills i m]
  obtain ⟨x, rfl⟩ := Colours.mem_cube.1 m
  have r := (b a).source
  have form (j) := ((r j).form _).mul (((r j).form_x i).sub ((r j).step i (t j).mem (t j).off (t j).on))
  dsimp only [δ]; rw [eq 0 v i, (b a).act_into (r · |>.form v) (r · |>.form v) ((b a).commute _), eq 0 v i]
  exact (b a).act_into form form (fun i j => ((b a).commute _ i j).mul_right (comm a i j)) x

theorem le_of_lifts {L L' L'' : α → 𝒜.Line} {q q' d N} (y : Valid ⟨L, L', q, d⟩ U) (y' : Valid ⟨L, L'', q', d⟩ U) (split : Split ⟨L, L', q, d⟩ U w)
    (split' : Split ⟨L, L'', q', d⟩ U w) (z : Splits 𝒜 N (fun _ : Unit => N) (U \ V) w) (sub : V ⊆ U) (oL : ∀ j, 𝒜.sites (L j) ⊆ V) (od : ∀ a i j, On V (d a i j).graph)
    (ker : ∀ a j, (q a j).ker ≤ (q' a j).ker ∧ ∃ B ≤ (q a j).ker, On V B ∧ (q' a j).ker = B ⊔ N) (pw : 0 ≤ w) (pη : 0 ≤ η)
    (pos : ∀ i s, (dim G ι + 1) * w < 𝒜.width (L i) s + x s) (b : ∀ k ≤ dim G ι + 1, ∀ j ∈ Set.Icc a (a + dim G ι), HomologyLe ⟨L, L', q, d⟩ j (x + k • fun _ => w) η) :
    HomologyLe ⟨L, L'', q', d⟩ a x ((dim G ι + 1) * 2 ^ (dim G ι + 1) * η) := by
  obtain ⟨n, p, u, o, cp, cu, dis, out⟩ := exists_parts (dim G ι)
  obtain ⟨E, l, e, i⟩ := 𝒜.exists_apart (x - p.card • fun _ => w) y.countable
  obtain ⟨C⟩ := nonempty_colours (𝒜 := 𝒜) (n := n) (u := fun _ _ => w) (y.countable.union (𝒜.countable E)) fun _ _ => pw
  choose f into kills tint using fun c => C.eventually_split_quotients_along_colour (c := c) (fun _ : Unit => z) ((y.countable.mono sub).union (𝒜.countable E)) (by sites) (by sites) fun _ => le_rfl
  replace pos (i s) : 0 < 𝒜.width (L i) s + 𝒜.width E s := by simp [e, cp]; linarith [pos i s]
  obtain ⟨R, s, s', t⟩ := ((y.shows C split l i le_rfl pos).and ((y'.shows C split' l i le_rfl pos).and (eventually_all.2 tint))).exists
  have off (s) := Set.disjoint_union_left.1 (C.off_line (s := s) fun i _ => C.off i)
  have line (s) := 𝒜.isLine_mul.2 ⟨l, C.isLine_line, (off s).2⟩
  have far (s) : Disjoint U (𝒜.sites (E * C.line s)) := 𝒜.sites_mul .. ▸ i.union_right (off s).1
  have wide {t} (i : p ⊆ t) : 𝒜.width (E * C.line t) = x + (t \ p).card • fun _ => w := by
    rw [𝒜.width_mul, C.width_line, ← Finset.sum_sdiff i, e, Finset.sum_const, Finset.sum_const]; abel
  have on (c) : On Vᶜ (C.x c - f c () ()).graph := op_sub (by sites [C.on c, C.off c]) (On.mono (t c () ()).off (Set.compl_subset_compl.2 fun _ m => .inl (.inl m)))
  choose g lifts using fun c => s.exists_lifts s' (c := c) (p := f c () ())
    (fun j => { t c () () with off := On.mono (t c () ()).off (by gcongr; exact (𝒜.sites_mul ..).trans_subset (Set.union_subset_union_left _ (oL j))) })
    (fun a j => have ⟨_, _, _, e⟩ := (ker a j).2; (le_sup_of_le_right (into c () ())).trans e.ge) (fun a j => by
      obtain ⟨B, le, o, e⟩ := (ker a j).2; rw [e]; refine sup_le (fun v m => ?_) fun v m => ?_ <;> rw [Op.mem_ker, Op.mul_apply]
      · exact Op.mem_ker.1 (le (Twigs.apply_mem (v := v ()) (On.indep_compl o (on c)) m))
      · have := Op.mem_ker.1 (kills c () m); rw [Fintype.sum_unique] at this; exact (congrArg (q a j) this).trans (map_zero _)) fun a i j => Twigs.commute (od a i j) (on c)
  have cube : IsCube (C.cube R (L · * E)) _ := IsCube.isCube_pi ((s.q 0).source · |>.isCube)
  have main := hom_le_of_lifts (a := a) cube.mono s'.acts (s'.injects (p := p) (o := o) (by omega) fun _ _ _ => le_rfl) s.acts (s.injects (by omega) fun _ _ _ => le_rfl) s.zero
    (fun a v m => mem_ker.2 (((s.q a).mat _).ker_le' ((s'.q a).mat _) (fun v m => by
      rw [mem_ker, mat_diagonal] at m ⊢; exact funext fun j => Op.mem_ker.1 ((ker a j).1 (x := fun _ => v j) (Op.mem_ker.2 (congrFun m j)))) (mem_ker.1 m)))
    out dis (cube.onto (by simp) (by omega)) (mul_nonneg R.sec.scale_pos.le pη) lifts fun t lo hi j m => (s.eq ..).trans_le
      (mul_le_mul_of_nonneg_left (b _ (hi.trans cu.le) j ⟨m.1, by have := m.2; omega⟩ y (line t) (far t) (wide lo)) R.sec.scale_pos.le)
  replace main := (s'.eq p a).ge.trans main; rw [cu] at main; push_cast at main
  have k := y'.le (a := a) (line p) (far _); rw [wide le_rfl, Finset.sdiff_self, Finset.card_empty, zero_smul, add_zero] at k
  exact k.mono (le_of_mul_le_mul_left (by linarith) R.sec.scale_pos)

theorem Valid.le_mul (y : Y.Valid U) (split : Y.Split U w) (k : Cuts r E V) (z : Splits 𝒜 r.ker (fun _ : Unit => r.ker) V w') (k' : Cuts e (1 : 𝒜.Line) V) (i : e * e = e)
    (c : 𝒜.const e.graph) (l : e.ker ≤ r.ker) (d : Disjoint U V) (pw : 0 ≤ w) (pw' : 0 < w') (pη : 0 ≤ η) (pos : ∀ i s, (dim G ι + 1) * (w + w') < 𝒜.width (Y.line i) s + x s)
    (b : ∀ k ≤ dim G ι + 1, ∀ j ∈ Set.Icc a (a + dim G ι), Y.HomologyLe j (x + k • fun _ => w + w') η) : (Y.mul r E).HomologyLe a x ((dim G ι + 1) * 2 ^ (dim G ι + 1) * (‖e‖ * η)) :=
  le_of_lifts (V := U) (y.mul k' d) (y.mul k d) (split.mul y (k'.splits i) k'.on d pw pw') (split.mul y z k.on d pw pw')
    (z.mono ((y.mul k d).countable.mono Set.sdiff_subset) (by sites) (by simpa)) (by simp) (y.line · |>.2) (y.d · · · |>.2) (fun a j => by
      beta_reduce; rw [ker_mul (y.q a j).2 (On.mono k.on d.subset_compl_left), ker_mul (y.q a j).2 (On.mono k'.on d.subset_compl_left)]
      exact ⟨sup_le_sup_left l _, _, le_sup_left, Twigs.ker_mem (y.q a j).2, rfl⟩) (by positivity) (mul_nonneg (Op.rk_range (x := e) ▸ rk_nonneg _) pη) pos
    fun n p j q => (b n p j q).mul_const y k' c d

end Pre
end SteinbergForms.Cycle.Small

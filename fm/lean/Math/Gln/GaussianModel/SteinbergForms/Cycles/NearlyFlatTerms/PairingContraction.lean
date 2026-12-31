import Gln.GaussianModel.SteinbergForms.Cycles.NearlyFlatTerms.DistributiveCoranks
import Gln.GaussianModel.SteinbergForms.Cycles.EdgeWidthAdditivity
import Gln.GaussianModel.SteinbergForms.Cycles.EulerCharacteristics

noncomputable section
namespace SteinbergForms.Cycle.Joint
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P α : Type} [MulAction G P] [Finite α] {S : Variety Ω G P} {F k : S.Ground} {U V R : Set Site}
  {Y Y' : Term Ω G P Unit Unit} {M N N' : Tuple Ω G P Unit} {T : Stop Ω G P Unit} {v w x ε : ℝ} {e : G → ℝ}
set_option linter.unusedSectionVars false

theorem space_eq (N : Tuple Ω G P Unit) : N.space = (N.frame ()).space := by simp [Tuple.space]
theorem sites_eq (N : Tuple Ω G P Unit) : N.sites = (N.frame ()).sites := Set.iUnion_const (N.frame ()).sites
theorem unit_eq (N : Tuple Ω G P Unit) : N.unit = (N.frame ()).unit := by simp [Tuple.unit]

theorem diagonalSum_eq_translate (T : Stop Ω G P Unit) (N : Tuple Ω G P Unit) (g) : T.edgeDiagonal N id g = ((N.frame ()).translate (g ())⁻¹).D (T.frame ()) (T.cell ()) := by
  simpa [Stop.edgeDiagonal, space_eq] using ((N.frame ()).translate (g ())⁻¹).D_le_left ..

abbrev dot (Y Y' : Term Ω G P Unit Unit) (N : Tuple Ω G P Unit) (g : G × G) : ℝ := Y.pairing Y' N id (fun _ => g.1) id fun _ => g.2

def Sides (Y Y' : Term Ω G P Unit Unit) (F : S.Ground) (R : Set Site) : Prop := ∃ U V, Y.Valid F U ∧ Y'.Valid F V ∧ Disjoint U V ∧ U ∪ V ⊆ R

theorem Sides.symm : Sides Y Y' F R → Sides Y' Y F R | ⟨U, V, y, z, d, l⟩ => ⟨V, U, z, y, d.symm, Set.union_comm U V ▸ l⟩
theorem Sides.mono : Sides Y Y' F R → R ⊆ U → Sides Y Y' F U | ⟨U, V, y, z, d, l⟩, k => ⟨U, V, y, z, d, l.trans k⟩
theorem Sides.valid : Sides Y Y' F R → Y.Valid F R | ⟨_, _, y, _, _, l⟩ => y.mono (Set.subset_union_left.trans l)

theorem Sides.hang : Sides Y Y' F R → T.IsSlim F v → (∀ i, S.Fits (T.frame i) (Y.cell i)) → Disjoint R T.sites → Sides (Y.hang T) Y' F (R ∪ T.sites)
  | ⟨U, V, y, z, d, l⟩, t, f, o => ⟨_, V, y.hang' t.mem (t.fits t) f (by sites), z, by sites, by sites⟩

theorem excess_sup_inf {A X Q B : Ω.Sub Unit} (a : A ≤ Q) (b : B ≤ Q) : exc A (B ⊔ X ⊓ Q) = exc A (B ⊔ X) := by
  rw [← sup_inf_assoc_of_le _ b, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_comm _ Q, ← inf_assoc, inf_eq_left.2 a]

theorem excess_inf_three_eq_sup {A B C X Z : Ω.Sub Unit} (x : X ≤ A) (z : Z ≤ C) : exc (A ⊓ B ⊓ C) (X ⊓ C ⊔ Z ⊓ A) = exc (A ⊓ B ⊓ C) (X ⊔ Z) := by
  rw [excess_sup_inf (inf_le_left.trans inf_le_left) (inf_le_left.trans x), sup_comm, excess_sup_inf inf_le_right z, sup_comm]

theorem Sides.dot_le (h : Sides Y Y' F R) (g) : dot Y Y' N g ≤ exc (Y.space ⊓ N.space) (Y.edgeDiagonal N id fun _ => g.1) / N.unit := by
  refine le_trans (div_le_div_of_nonneg_right ?_ N.unit_pos.le) (Y.number_le_quotRank_relations_div (N := N) ..)
  rw [excess_inf_three_eq_sup ((Term.null_le h.valid.rel_le).trans inf_le_left) ((Term.null_le h.symm.valid.rel_le).trans inf_le_left), pow_unit]
  exact excess_mono₃ inf_le_left le_sup_left

theorem exc_sup_inf_sup_of_indep {A C X D : Ω.Sub Unit} (a : A ≤ C) (x : X ≤ C) (i : Indep D C) {B} (j : Indep B C) : exc A (X ⊔ D ⊓ C ⊔ B) = exc A (X ⊔ D ⊔ B) := by
  rw [← excess_sup_inf a (sup_le x inf_le_right), sup_assoc, ← i.sup_inf j, excess_sup_inf a x, sup_assoc]

theorem excess_null₂ {A B : Ω.Sub Unit} (y : Y.Valid F U) (d : Disjoint U N.sites) (a : A ≤ Y.top ⊓ N.space) {C} (l : C ≤ N.space) (i : Indep B N.space)
    (o : On Uᶜ (C ⊔ B)) (g) : exc A (Y.null N id g ⊔ (C ⊔ B)) = exc A (Y.rel ⊔ Y.edgeDiagonal N id g ⊔ (C ⊔ B)) := by
  have t := Y.diagonalSum_le_inf N id g
  rw [← exc_sup_inf_sup_of_indep (C := Y.source) (a.trans (inf_le_left.trans inf_le_left)) (y.rel_le.trans inf_le_left) (by sites [y.on_source, Y.on_path_relations N id g])
    (by sites [y.on_source]), Term.null, Term.top]; simp only [pow_unit]
  rw [inf_assoc, inf_eq_right.2 (t.trans inf_le_left), inf_comm Y.source]
  convert exc_sup_inf_sup_of_indep (a.trans inf_le_right) (sup_le (inf_le_left (b := Y.source) |>.trans (t.trans inf_le_right)) l) (On.indep y.on_rel N.on_space d) i using 2 <;> ac_rfl

theorem dot_eq (y : Y.Valid F U) (z : Y'.Valid F V) (d : Disjoint U V) (o : Disjoint (U ∪ V) N.sites) (g) : dot Y Y' N g =
    exc (Y.top ⊓ N.space ⊓ Y'.top) (Y.rel ⊔ ((Y.edgeDiagonal N id fun _ => g.1) ⊔ (Y'.rel ⊔ Y'.edgeDiagonal N id fun _ => g.2))) / N.unit := by
  obtain ⟨o, p⟩ := Set.disjoint_union_left.1 o
  have l := Term.null_le (M := N) (π := id) (g := fun _ => g.2) z.rel_le; rw [pow_unit] at l
  rw [dot, Term.pairing, excess_inf_three_eq_sup ((Term.null_le y.rel_le).trans inf_le_left) (l.trans inf_le_left), ← sup_bot_eq (Y'.null ..),
    excess_null₂ y o inf_le_left (l.trans inf_le_right) .bot_left (by sites [z.on_null N id fun _ => g.2]), sup_bot_eq, sup_comm, sup_comm Y.rel,
    excess_null₂ z p (le_inf inf_le_right (inf_le_left.trans inf_le_right)) ((Y.diagonalSum_le_inf ..).trans inf_le_right) (On.indep y.on_rel N.on_space o)
      (by sites [y.on_rel, y.sites, Y.on_path_relations N id fun _ => g.1])]
  congr 2; ac_rfl

theorem dot_nonneg (g) : 0 ≤ dot Y Y' N g := div_nonneg (exc_nonneg ..) N.unit_pos.le

variable [IsRich Ω]

theorem continuous_relations_const (j : T.Joins S N id) : Continuous fun g : G => T.edgeDiagonal N id fun _ => g := by
  simp only [diagonalSum_eq_translate]; exact (S.continuous_D (j.fits' ()) (j.fits ()) (by simpa only [sites_eq] using j.disjoint.symm)).comp continuous_inv

theorem integrable_dot (n : Integrable e) (j : Y.Joins S N id) (j' : Y'.Joins S N id) {s : G → G × G} (c : Continuous s) :
    Integrable fun g => e g * dot Y Y' N (s g) := by
  have a := (continuous_relations_const j).comp c.fst; have b := (continuous_relations_const j').comp c.snd; simp only [Function.comp_def] at a b
  refine n.mul_bdd (Continuous.aestronglyMeasurable (by unfold dot Term.pairing Term.null; fun_prop)) (c := 1 / N.unit) (.of_forall fun g => ?_)
  rw [Real.norm_of_nonneg (dot_nonneg _)]; exact div_le_div_of_nonneg_right ((excess_le_rk₂ ..).trans (rk_le_one _)) N.unit_pos.le

variable [S.Smooth]

open Minors.Modules in
theorem Sides.tendsto_dot (h : Sides Y Y' F R) (r : R.Countable) {l : Filter ℕ} [l.NeBot] {β : ℕ → Cell G} (thin : Tendsto β l G.thin)
    (slim : ∀ᶠ i in l, Stop.IsSlim ⟨M, fun _ => β i⟩ F v) (f : S.Fits (M.frame ()) (Y.cell ())) (f' : S.Fits (N.frame ()) (Y'.cell ()))
    (m : M.IsFresh F R fun _ _ => w) (n : N.IsFresh F (R ∪ M.sites) fun _ _ => x) (n' : N'.IsFresh F R fun _ _ => x + w) (g) :
    Tendsto (fun i => dot (Y.hang ⟨M, fun _ => β i⟩) Y' N g / (M.unit * (β i).area)) l (𝓝 (dot Y Y' N' g)) := by
  have a := h.valid; have b := h.symm.valid; obtain ⟨U, V, y, z, d, s⟩ := h
  obtain ⟨o, p⟩ := Set.disjoint_union_left.1 n.off
  let B : StarFamily Unit Unit S := ⟨Option.elim' N fun _ => M.shift fun _ => g.1, Option.rec (fun _ => f'.mem) fun _ _ => S.translate_mem f.mem _,
    by rintro (_ | _) (_ | _) n; exacts [(n rfl).elim, p.symm, p, (n rfl).elim]⟩
  let q : Probe Unit Bool R S := ⟨(cond · Y.toTuple Y'.toTuple), fun b _ => cond b ((Y.cell ()).about g.1) ((Y'.cell ()).about g.2),
    Bool.rec (fun _ => ⟨g.2⁻¹, by simpa [Cell.about_about] using z.fits ()⟩) fun _ => ⟨g.1⁻¹, by simpa [Cell.about_about] using y.fits ()⟩, Bool.rec b.sites a.sites⟩
  have := B.tendsto_excess₂ .univ (l := l) (α := fun i _ _ => g.1⁻¹ • (β i).about g.1) (p := q) (v := (cond · (some ()) none)) (U := N')
    (fun _ _ => ((tendsto_conj g.1).comp thin).congr fun _ => by ext; simp [mul_assoc]) r (Option.forall.2 ⟨o, fun _ => m.off⟩)
    ⟨n'.off, fun k => F.subset (n'.mem k), fun k => by simp [StarFamily.width, B, StarFamily.root, StarFamily.leaves, n'.width, n.width, m.width, Pi.add_def]⟩
    (Bool.rec ⟨fun _ => by simpa [q, B] using f'.wide, by simp⟩ ⟨fun _ => by simpa [q, B] using f.wide, by simp⟩)
    (Class.inf _ a.on_top b.on_top) (Class.sup _ a.on_rel b.on_rel)
  rw [dot_eq y z d (n'.off.mono_left s)]
  convert this.congr' (slim.mono fun i t => ?_) using 3
  · congr 1; ac_rfl; simp [Probe.rel, Minors.Modules.hang, q, Joint.diagonalSum_eq_translate, Frame.D_translate_left]; ac_rfl
  have off := m.off
  beta_reduce
  rw [dot_eq (y.hang' t.mem (t.fits t) (fun _ => f) (show Disjoint U M.sites by sites)) z (show Disjoint (U ∪ M.sites) V by sites)
    (show Disjoint (U ∪ M.sites ∪ V) _ by sites), Term.hang_rel, Term.hang_top, Term.hang_toStop, pow_unit, div_div,
    excess_null₂ (N := M) y (by sites) (inf_le_left.trans inf_le_left) ((Stop.diagonalSum_le_inf ..).trans inf_le_left)
      (by sites [z.on_rel, z.sites, Y'.on_path_relations N id fun _ => g.2, M.on_space]) (Class.sup _ (On.mono (Stop.on_path_relations ..) (show M.sites ∪ _ ⊆ _ by sites))
        (by sites [z.on_rel, z.sites, Y'.on_path_relations N id fun _ => g.2]))]
  congr 1
  · congr 1
    · simp [StarFamily.top, B]; ac_rfl
    · simp [Probe.rel, StarFamily.starDiagonals, Minors.Modules.hang, q, B, Joint.diagonalSum_eq_translate, Frame.D_translate_left, Frame.D_translate_right, Cell.about_about]; ac_rfl
  · simp [StarFamily.unit_eq, B]

theorem Sides.tendsto_integral (h : Sides Y Y' F R) (r : R.Countable) {β : ℕ → Cell G} (thin : Tendsto β atTop G.thin)
    (slim : ∀ᶠ i in atTop, Stop.IsSlim ⟨M, fun _ => β i⟩ F v) (f : S.Fits (M.frame ()) (Y.cell ())) (f' : S.Fits (N.frame ()) (Y'.cell ()))
    (m : M.IsFresh F R fun _ _ => w) (n : N.IsFresh F (R ∪ M.sites) fun _ _ => x) (n' : N'.IsFresh F R fun _ _ => x + w) (one : 1 ≤ x) (i : Integrable e)
    {s : G → G × G} (c : Continuous s) :
    Tendsto (fun i => ∫ g, |(M.unit * (β i).area)⁻¹ * (e g * dot (Y.hang ⟨M, fun _ => β i⟩) Y' N (s g)) - e g * dot Y Y' N' (s g)|) atTop (𝓝 0) := by
  obtain ⟨o, p⟩ := Set.disjoint_union_left.1 n.off
  have pw : 0 < w := by simpa [m.width] using (M.frame ()).width_pos
  have k := integrable_dot i ⟨n'.off.mono_left h.valid.sites, h.valid.fits, fun _ => f.of_width_le (F.subset (n'.mem _)) fun _ => by simp [m.width, n'.width]; linarith⟩
    ⟨n'.off.mono_left h.symm.valid.sites, h.symm.valid.fits, fun _ => f'.of_width_le (F.subset (n'.mem _)) fun _ => by simp [n.width, n'.width, pw.le]⟩ c
  rw [← integral_zero G ℝ (μ := volume)]
  refine tendsto_integral_filter_of_dominated_convergence (fun g => |e g| * G.vol (fun _ => x + w + 1) + |e g * dot Y Y' N' (s g)|) (slim.mono fun j t =>
    (((integrable_dot (Y := Y.hang _) i (n.joins (fun _ _ => one) t Set.subset_union_right id)
      ⟨o.mono_left h.symm.valid.sites, h.symm.valid.fits, fun _ => f'⟩ c).const_mul _).sub k).abs.1) (slim.mono fun j t => .of_forall fun g => ?_)
    ((i.abs.mul_const _).add k.abs) (.of_forall fun g => ?_)
  · have := M.unit_pos; have := N.unit_pos; have := (β j).area_nonneg
    rw [Real.norm_eq_abs, abs_abs]; grw [abs_sub]; rw [inv_mul_eq_div, mul_div_assoc, abs_mul, abs_of_nonneg (div_nonneg (dot_nonneg _) (by positivity))]; gcongr
    refine div_le_of_le_mul₀ (by positivity) (G.vol_nonneg fun _ => by dsimp; positivity) (((h.hang t (fun _ => f) m.off).dot_le _).trans ((div_le_iff₀ N.unit_pos).2 ?_))
    have z := S.excess_diagonal_le₃ ((t.fits_of () (n.mem ()) (by simp [n.width, one])).translate (s g).1⁻¹) (t.fits t ()) (by simpa [sites_eq] using p.symm)
    rw [Term.hang_toStop, diagonalSum_eq_translate, space_eq, space_eq, inf_comm]; refine z.trans ?_
    simp only [Frame.translate_unit, Frame.translate_width, ← unit_eq, m.width, n.width]
    grw [G.vol_mono (b := fun _ => x + w + 1) (fun a => by have := (β j).peak_nonneg a; have := S.bound_pos; dsimp; positivity)
      fun a => by have : 2 * S.bound * (β j).peak a ≤ 1 := t.peak () a; dsimp; linarith]
    exact le_of_eq (by ring)
  · simpa only [inv_mul_eq_div, mul_div_assoc, sub_self, abs_zero] using (((h.tendsto_dot r thin slim f f' m n n' (s g)).const_mul (e g)).sub_const (e g * dot Y Y' N' (s g))).abs

def Close (f g : G → ℝ) (ε : ℝ) : Prop := Integrable (fun x => f x - g x) ∧ ∫ x, |f x - g x| ≤ ε

theorem Close.trans {f g h : G → ℝ} {δ} (a : Close f g ε) (b : Close g h δ) : Close f h (ε + δ) :=
  have i : Integrable fun x => f x - h x := by simpa [Pi.add_def] using a.1.add b.1
  ⟨i, (integral_mono i.abs (a.1.abs.add b.1.abs) fun _ => abs_sub_le ..).trans ((integral_add a.1.abs b.1.abs).trans_le (add_le_add a.2 b.2))⟩

theorem exists_path (le : k.GroundFieldLe F) (i : Integrable e) {s : G → G × G} (c : Continuous s) {Q : Cell G → Prop} (q : ∀ᶠ β in G.thin, Q β) (ws : List ℝ)
    (b : ∀ w ∈ ws, w ∈ Set.Icc 1 v) {Y Y' : α → Term Ω G P Unit Unit} {x : α → ℝ} (h : ∀ a, Sides (Y a) (Y' a) F R) (r : R.Countable)
    (f : ∀ w ∈ ws.head?, ∀ a j, S.bound * ((Y a).cell ()).peak j ≤ w) (f' : ∀ a, 1 ≤ x a ∧ ∀ j, S.bound * ((Y' a).cell ()).peak j ≤ x a)
    {N' : ℝ → Tuple Ω G P Unit} (n' : ∀ x ≥ 1, (N' x).IsFresh k R fun _ _ => x + ws.sum) (p : 0 < ε) :
    ∃ (l : List (Stop Ω G P Unit)) (C : ℝ) (N : ℝ → Tuple Ω G P Unit), l.Forall₂ (fun T w => Q (T.cell ()) ∧ ∀ i a, (T.frame i).width a = w) ws ∧ IsPath k v R l ∧
      (∀ x ≥ 1, (N x).IsFresh k (R ∪ sitesOf l) fun _ _ => x) ∧
      ∀ a, Close (fun g => C * (e g * dot ((Y a).along l) (Y' a) (N (x a)) (s g))) (fun g => e g * dot (Y a) (Y' a) (N' (x a)) (s g)) ε := by
  induction ws generalizing Y R N' ε with
  | nil => exact ⟨[], 1, N', .nil, trivial, by simpa using n', fun a => by simp [Close, p.le]⟩
  | cons w ws ind =>
  obtain ⟨b, bs⟩ := List.forall_mem_cons.1 b
  have up {M : Tuple Ω G P Unit} {U w} (h : M.IsFresh k U w) : M.IsFresh F U w := { h with mem i := le.frames (h.mem i) }
  have sum : 0 ≤ ws.sum := List.sum_nonneg fun s m => zero_le_one.trans (bs s m).1
  obtain ⟨M, m⟩ := k.exists_isFresh r (w := fun (_ : Unit) _ => w) fun _ _ => one_pos.trans_le b.1
  have : Nonempty (Tuple Ω G P Unit) := ⟨M⟩
  choose! N n using fun (x : ℝ) (l : 1 ≤ x) => k.exists_isFresh (r.union M.countable) (w := fun (_ : Unit) _ => x + ws.sum) fun _ _ => by positivity
  obtain ⟨β, thin⟩ := G.thin.exists_seq_tendsto
  have := S.bound_pos
  have slim : ∀ᶠ j in atTop, Stop.IsSlim ⟨M, fun _ => β j⟩ k v := by
    filter_upwards [thin.eventually (Cell.thin_peak_le (w := fun _ => 1 / (2 * S.bound)) fun _ => by positivity), thin.eventually (S.thin_fits (k.subset (m.mem ())))] with j p q
    exact ⟨m.mem, by simpa [m.width] using b, fun _ => q.small, fun _ a => (le_div_iff₀' (by positivity)).1 (p a)⟩
  have slim' : ∀ᶠ j in atTop, Stop.IsSlim ⟨M, fun _ => β j⟩ F v := slim.mono fun _ t => { t with mem := (up m).mem }
  have fit (a) : S.Fits (M.frame ()) ((Y a).cell ()) := ⟨k.subset (m.mem _), ((h a).valid.fits _).small, m.width _ ▸ f w rfl a⟩
  have o (a) := up (n _ (f' a).1)
  have fit' (a) : S.Fits ((N (x a)).frame ()) ((Y' a).cell ()) :=
    ⟨F.subset ((o a).mem _), ((h a).symm.valid.fits _).small, (o a).width _ ▸ fun j => le_add_of_le_of_nonneg ((f' a).2 j) sum⟩
  have one (a) : 1 ≤ x a + ws.sum := le_add_of_le_of_nonneg (f' a).1 sum
  have o' (a) : (N' (x a)).IsFresh F R fun _ _ => x a + ws.sum + w := by convert up (n' _ (f' a).1) using 3; rw [List.sum_cons]; ring
  obtain ⟨j, t, t', qj, z⟩ := (slim.and (slim'.and ((thin.eventually q).and (eventually_all.2 fun a =>
    ((h a).tendsto_integral r thin slim' (fit a) (fit' a) (up m) (o a) (o' a) (one a) i c).eventually_le_const (half_pos p))))).exists
  generalize (M.unit * (β j).area)⁻¹ = D at z
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt (half_pos p) |D|
  obtain ⟨l, C, N₁, shape, path, fresh, near⟩ := ind bs (fun a => (h a).hang t' (fun _ => fit a) m.off) (r.union M.countable)
    (fun w m _ a => by have : 2 * S.bound * (β j).peak a ≤ 1 := t.peak () a; change _ * (β j).peak a ≤ _; linarith [(bs w (List.mem_of_mem_head? m)).1]) n d
  refine ⟨⟨M, fun _ => β j⟩ :: l, D * C, N₁, .cons ⟨qj, by simp [m.width]⟩ shape, ⟨t, m.off, path⟩, by simpa only [sitesOf_cons, Set.union_assoc] using fresh, fun a => ?_⟩
  rw [← add_halves ε]
  refine .trans ?_ ⟨((integrable_dot (Y := (Y a).hang _) i ((o a).joins (fun _ _ => one a) t' Set.subset_union_right id)
    ⟨(o a).off.mono_left ((h a).symm.valid.sites.trans Set.subset_union_left), (h a).symm.valid.fits, fun _ => fit' a⟩ c).const_mul _).sub
    (integrable_dot i ⟨(o' a).off.mono_left (h a).valid.sites, (h a).valid.fits, fun _ => (fit a).of_width_le (F.subset ((o' a).mem _)) fun _ => ?_⟩
      ⟨(o' a).off.mono_left (h a).symm.valid.sites, (h a).symm.valid.fits, fun _ => (fit' a).of_width_le (F.subset ((o' a).mem _)) fun _ => ?_⟩ c), z a⟩
  · simp only [Close, mul_assoc D, ← mul_sub D, abs_mul D, integral_const_mul]
    exact ⟨(near a).1.const_mul D, (mul_le_mul_of_nonneg_left (near a).2 (abs_nonneg D)).trans small.le⟩
  · simp [m.width, (o' a).width]; linarith [one a]
  · simp [(o a).width, (o' a).width]; linarith [b.1]

end SteinbergForms.Cycle.Joint

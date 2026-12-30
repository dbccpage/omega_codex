import Gln.GaussianModel.SteinbergForms.Canonical.Forms.NearlyIntegralRing
import Gln.GaussianModel.SteinbergForms.Canonical.Forms.Frames
import Gln.GaussianModel.SteinbergForms.Canonical.Forms.ToricMonomials

noncomputable section
namespace SteinbergForms.Canonical.Forms
open GaussianFoundations RankTwoForms Filter Topology Filling Filling.FilledFibreForms Finset
open ValuedField hiding Lies Apart vol
open GaussianFoundations.Laurent (Lies lies_pi)
open SteinbergRankThree (Bop)
open Divisor (std)
open Forms.Frames (Takes)

variable {m : ℕ} {a b c : Type} [Fintype a] [Fintype b] [Fintype c] {S : Set Site}

theorem exists_fixing {α : Type} [MulAction Laurent.Sym α] {x : α} {g : Laurent.Sym} (c : S.Countable) (h : Lies Sᶜ x) (k : Lies Sᶜ (g • x)) :
    ∃ p : Laurent.Sym, (∀ s ∈ S, p s = s) ∧ p • x = g • x := by
  classical
  obtain ⟨U, l, d, h⟩ := (h.inter (inv_smul_smul g x ▸ k.image g⁻¹)).exists_countable
  replace l s (h : s ∈ U) : s ∉ S ∧ g s ∉ S := by simpa using l h
  obtain ⟨p, e⟩ := Site.exists_extend (c.union d) (f := fun s => if s ∈ S then s else g s) fun _ _ _ _ => by have := g.injective; grind
  exact ⟨p, by grind, h.congr (by grind)⟩

namespace ChartWithDepth
variable {τ} (C : ChartWithDepth m τ) {w w' : Width}

def scaled : Width →+ Width := .mk' (fun w k => C.scale k * w (C.swap k)) fun _ _ => funext fun _ => mul_add ..

theorem scaled_apply (w k) : C.scaled w k = C.scale k * w (C.swap k) := rfl
theorem scaled_mono : Monotone C.scaled := fun _ _ h k => mul_le_mul_of_nonneg_left (h _) (C.scale_pos k).le
theorem scaled_nonneg (h : 0 ≤ w) : 0 ≤ C.scaled w := by simpa using C.scaled_mono h

def unit : ℝ := letI := C.datum; C.θ * rk (C.Y.frame (std _ (C.scaled 1)))

theorem unit_pos : 0 < C.unit := let := C.datum; mul_pos C.pos (C.Y.rk_frame_pos fun k => by simpa [scaled_apply] using C.scale_pos k)

theorem rk_frame (w) : letI := C.datum; C.θ * rk (C.Y.frame (std _ (C.scaled w))) = C.unit * vol m w := by
  let := C.datum
  have e k x : max (C.scale k * x) 0 = C.scale k * max x 0 := by simp [mul_max_of_nonneg _ _ (C.scale_pos k).le]
  rw [vol, ← Equiv.prod_comp C.swap]
  simp only [unit, Frames.rk_frame, Divisor.volume, Divisor.deg_std, scaled_apply, e]; simp; ring

def integral (w : Width) : AddSubgroup C.Fun := letI := C.datum
  { carrier := {f | C.Y.Integral (std _ (C.scaled w)) f}, zero_mem' := .zero, add_mem' := .add, neg_mem' := .neg }

theorem integral_mono : Monotone C.integral := let := C.datum; fun _ _ l _ h => Frames.integral_mono h (Frames.std_mono (C.scaled_mono l))
theorem one_integral : 1 ∈ C.integral 0 := by let := C.datum; simpa [integral] using Filling.Forms.Integral.one
theorem const_integral {c : Bop C.K} (h : Low 0 c) : (fun _ => c) ∈ C.integral 0 := by
  let := C.datum; simpa [integral] using Filling.Forms.Integral.const (Bop.norm_le_one_iff.2 h.1)

theorem mul_integral {f g} (h : f ∈ C.integral w) (k : g ∈ C.integral w') : f * g ∈ C.integral (w + w') := let := C.datum; Filling.Forms.Integral.mul h k (by simp)

def strict : Subring C.Fun where
  carrier := {f | ∃ w, f ∈ C.integral w}
  zero_mem' := ⟨0, zero_mem _⟩
  one_mem' := ⟨0, C.one_integral⟩
  neg_mem' h := h.imp fun _ => neg_mem
  add_mem' := fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, add_mem (C.integral_mono le_sup_left h) (C.integral_mono le_sup_right k)⟩
  mul_mem' := fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, C.mul_integral h k⟩

instance : Filtered C.strict := ⟨fun w => (C.integral w).comap C.strict.subtype.toAddMonoidHom, fun _ _ l _ => (C.integral_mono l ·), C.one_integral, C.mul_integral, (·.2)⟩

theorem smul_integral (g : Laurent.Sym) {f} (h : f ∈ C.integral w) : g • f ∈ C.integral w := let := C.datum; Filling.Forms.Integral.perm h g

instance : IsInvariantSubring Laurent.Sym C.strict := ⟨fun g _ h => h.imp fun _ => C.smul_integral g⟩

theorem lies_strict {f : C.strict} : Lies S f.1 ↔ ∀ y, (f.1 y).On S := ⟨fun h y => lies_iff_on.1 (h.apply y), fun h =>
  let := C.datum; have ⟨T, c, k⟩ := C.Y.exists_on f.2.choose_spec.1
  ⟨S ∩ T, by simp, c.mono (by simp), fun _ e => funext fun y => ((h y).inter (k y)).fixed e⟩⟩

instance : Sited C.strict := .sub _ (fun f h => (C.lies_strict (f := ⟨f, h⟩)).2 fun y => (f y).exists_on.choose_spec.2.mono (by simp))
  fun h => funext fun y => commute_of_indep_operators ((h.apply y).symm.apply y).symm

theorem low_strict (f : C.strict) : ∀ᶠ y in C.mean.ae, Low 0 (f.1 y) := by
  let := C.datum; exact (Fibre.integral_iff.2 f.2.choose_spec).vanishes.ae.mono fun _ h => ⟨by simpa using! h⟩

theorem takes {f : C.strict} {v u} (h : f ∈ form w) (o : Lies C.sitesᶜ f) (l : v + w ≤ u := by widths) : letI := C.datum; Takes C.Y (C.scaled v) (C.scaled u) f :=
  let := C.datum; .of h (C.lies_strict.1 (lies_sub.2 o)) (by simpa using C.scaled_mono l)

theorem exists_clear {α : Type} [MulAction Laurent.Sym α] [Laurent.Nominal α] (x : α) : ∃ g : Laurent.Sym, Lies C.sitesᶜ (g • x) :=
  let := C.datum; (Forms.exists_off C.Y.countable x x).imp fun _ h => h.1

theorem eventually_takes (v : b → Width) {f : Matrix a b C.strict} (o : Lies C.sitesᶜ f) :
    ∀ᶠ u in atTop, ∀ i j, letI := C.datum; Takes C.Y (C.scaled (v j)) (C.scaled u) (f.map (↑) i j) :=
  eventually_all.2 fun i => eventually_all.2 fun j => have ⟨_, h⟩ := Filtered.exists_form (f i j); (eventually_ge_atTop _).mono fun _ l => C.takes h ((o.apply i).apply j) l

theorem exists_depth (v : b → Width) (f : Matrix a b C.strict) : ∃ r, letI := C.datum; ∀ (g : Laurent.Sym) {T}, (∀ i j, Takes C.Y (C.scaled (v j)) T ((g • f).map (↑) i j)) →
    len (Frames.columns C.Y (C.scaled <| v ·) T ((g • f).map (↑))) (ball C.θ) = C.unit * r := by
  let := C.datum
  obtain ⟨p, o⟩ := C.exists_clear f
  obtain ⟨u, h⟩ := (C.eventually_takes v o).exists
  refine ⟨len (Frames.columns C.Y (C.scaled <| v ·) (C.scaled u) ((p • f).map (↑))) (ball C.θ) / C.unit, fun g T k => ?_⟩
  obtain ⟨q, fix, e⟩ := exists_fixing (g := g * p⁻¹) C.Y.countable o (by
    rw [mul_smul, inv_smul_smul]; exact lies_pi.2 fun i => lies_pi.2 fun j => lies_sub.1 (C.lies_strict.2 (k i j).2))
  rw [mul_smul, inv_smul_smul] at e
  rw [mul_div_cancel₀ _ C.unit_pos.ne', ← Frames.len_perm h fix, ← Frames.len_jets k (le_sup_left (b := C.scaled u)), ← e]
  exact Frames.len_jets (fun i j => ⟨(h i j).1.perm q, (h i j).2.perm fix⟩) le_sup_right

def depth (v : b → Width) (f : Matrix a b C.strict) : ℝ := (C.exists_depth v f).choose

theorem depth_eq {v : b → Width} {f : Matrix a b C.strict} {T} : letI := C.datum; (∀ i j, Takes C.Y (C.scaled (v j)) T (f.map (↑) i j)) →
    len (Frames.columns C.Y (C.scaled <| v ·) T (f.map (↑))) (ball C.θ) = C.unit * C.depth v f := by
  simpa only [one_smul] using! (C.exists_depth v f).choose_spec 1 (T := T)

theorem depth_smul (g : Laurent.Sym) (v) (f : Matrix a b C.strict) : C.depth v (g • f) = C.depth v f := by
  obtain ⟨p, o⟩ := C.exists_clear (g • f)
  obtain ⟨u, h⟩ := (C.eventually_takes v o).exists
  refine mul_left_cancel₀ C.unit_pos.ne' (((C.exists_depth v _).choose_spec p h).symm.trans ?_)
  rw [smul_smul] at h ⊢; exact (C.exists_depth v f).choose_spec _ h

abbrev value (f : C.strict) : Bop C.K := letI := C.datum; C.Y.gauss.value f

theorem depth_jets (v : b → Width) {f : Matrix a b C.strict} (g : Laurent.Sym) (o : Lies C.sitesᶜ (g • f)) : ∀ᶠ u in atTop, letI := C.datum
    C.unit * C.depth v f = len (image (fun j => Frames.jets C.Y (C.scaled u) (C.scaled (v j))) ((g • f).map C.value)) (ball C.θ) :=
  let := C.datum; (C.eventually_takes v o).mono fun _ h => C.depth_smul g v f ▸ ((Frames.len_jets h le_rfl).trans (C.depth_eq h)).symm

theorem value_mul {f : Matrix a b C.strict} {h : Matrix b c C.strict} {g : Laurent.Sym} (o : Lies C.sitesᶜ (g • f)) (p : Lies C.sitesᶜ (g • h)) :
    (g • (f * h)).map C.value = (g • f).map C.value * (g • h).map C.value := by
  let := C.datum
  let r (x : C.strict) (l : Lies C.sitesᶜ x) : C.Y.ringOff C.sites := ⟨x, ⟨_, x.2.choose_spec.1⟩, (C.takes x.2.choose_spec l (v := 0) le_rfl).2⟩
  ext1 i j
  have := map_sum (Rep.jets C.Y.gauss 0).φ (fun k => r _ ((o.apply i).apply k) * r _ ((p.apply k).apply j)) univ
  simp only [_root_.map_mul] at this
  exact .trans (congrArg C.Y.gauss.value (by simp [Matrix.mul_apply, smul_sum, r])) this

def strictLen : Len m C.strict := letI := C.datum
  have ball {E v} := (Frames.jets_le C.Y E v).trans inf_le_right
  { len := C.depth
    left v f h := by
      obtain ⟨g, o⟩ := C.exists_clear (f, h, f * h)
      simp only [Prod.smul_mk, Laurent.lies_prod] at o
      obtain ⟨u, i, j⟩ := ((C.depth_jets v g o.2.1).and (C.depth_jets v g o.2.2)).exists
      rw [← mul_le_mul_iff_right₀ C.unit_pos, i, j, C.value_mul o.1 o.2.1]
      refine image_left (fun _ => ball) fun i j => ?_
      have t := C.takes ((g • f) i j).2.choose_spec ((o.1.apply i).apply j) (v := 0) le_rfl
      simpa using! (C.Y.gauss.vanishes_iff_value t.1.1 t.2).1 t.1.vanishes
    right {_ _ _ _ _ _ v u} f h k := by
      obtain ⟨g, o⟩ := C.exists_clear (f, h, f * h)
      simp only [Prod.smul_mk, Laurent.lies_prod] at o
      obtain ⟨E, i, j⟩ := ((C.depth_jets u g o.1).and (C.depth_jets v g o.2.2)).exists
      rw [← mul_le_mul_iff_right₀ C.unit_pos, i, j, C.value_mul o.1 o.2.1]
      refine len_mono (image_right fun i j _ x => ?_) le_rfl (image_within (fun _ => ball) ..)
      have t := C.takes (f := (g • h) i j) (v := v j) (u := u i) (C.smul_integral g (k i j)) ((o.2.1.apply i).apply j)
      obtain ⟨_, p, rfl⟩ := (mem_act _).1 x; exact (mem_act _).2 ⟨_, t.mem p, (t.op ..).symm⟩
    blocks v u f h k := by
      obtain ⟨g, o⟩ := C.exists_clear (f, h, Matrix.fromBlocks f 0 0 h, Matrix.fromBlocks f k 0 h)
      simp only [Prod.smul_mk, Laurent.lies_prod] at o
      obtain ⟨E, e⟩ := ((C.depth_jets v g o.1).and <| (C.depth_jets u g o.2.1).and <| (C.depth_jets (Sum.elim v u) g o.2.2.1).and (C.depth_jets (Sum.elim v u) g o.2.2.2)).exists
      simp +singlePass only [← mul_le_mul_iff_right₀ C.unit_pos]; simp only [mul_add, e]
      convert image_blocks (fun _ => ball) (fun _ => ball) ((g • f).map C.value) ((g • h).map C.value) ((g • k).map C.value) using 4 <;>
        first | (funext j; cases j <;> rfl) | simp [Matrix.fromBlocks_smul, Matrix.fromBlocks_map, value]
    unit v := by
      have t (_ : Unit) := C.takes (v := v) (u := v) Filtered.one_mem (.of_fixed smul_one)
      refine mul_left_cancel₀ C.unit_pos.ne' ((C.depth_eq fun _ => t).symm.trans ((Frames.len_row t).trans ?_))
      simp [Frames.ideal, C.Y.act_self (C.Y.gauss.lattice_le_sub _), Frames.len_sections C.pos.le, C.rk_frame] }

theorem row_eq {v : b → Width} {x : b → C.strict} {T} : letI := C.datum; (∀ j, Takes C.Y (C.scaled (v j)) T (x j)) →
    len (Frames.ideal C.Y (C.scaled <| v ·) T (x ·)) (ball C.θ) = C.unit * C.strictLen.len v (.of fun _ : Unit => x) :=
  let := C.datum; fun h => (Frames.len_row h).symm.trans (C.depth_eq (f := .of fun _ => x) fun _ => h)

theorem row_eq' {v : b → Width} {x : b → C.strict} {T} (g : Laurent.Sym) : letI := C.datum; (∀ j, Takes C.Y (C.scaled (v j)) T (g • (x j).1)) →
    len (Frames.ideal C.Y (C.scaled <| v ·) T (g • x · |>.1)) (ball C.θ) = C.unit * C.strictLen.len v (.of fun _ : Unit => x) :=
  fun h => (C.row_eq (x := g • x) h).trans (congrArg _ (C.depth_smul g v (.of fun _ => x)))

theorem isForm {f : C.strict} (h : f ∈ form w) (o : Lies C.sitesᶜ f) : C.IsForm w f := ⟨h, C.lies_strict.1 (lies_sub.2 o)⟩

theorem image_eq {f : Matrix a b C.strict} {v u} (h : ∀ i j, C.IsForm w (f i j)) (l : v + w ≤ u := by widths) :
    C.image C.θ v u (f.map (↑)) = C.θ * C.strictLen.len (fun _ => v) f := by
  let := C.datum
  have t i j : Takes C.Y (C.scaled v) (C.scaled u) (f.map (↑) i j) := .of (w := C.scaled w) (h i j).1 (h i j).2 (by simpa using C.scaled_mono l)
  exact div_eq_of_eq_mul (right_ne_zero_of_mul C.unit_pos.ne') ((Frames.columns_eq t ▸ C.depth_eq t).trans (mul_right_comm ..))

@[simp] theorem size_smul (g : Laurent.Sym) (θ f) : C.size θ (g • f) = C.size θ f := by simp [Chart.size]

theorem le_strictLen (v) (x : C.strict) : vol m v * C.size C.θ x ≤ (C.strictLen.row v fun _ : Unit => x) * C.θ := by
  let := C.datum
  obtain ⟨g, o⟩ := C.exists_clear x
  have t := C.takes (g • x).2.choose_spec o (v := v) le_rfl
  have i := C.Y.gauss.le_len_act t.1 t.2 C.θ
  have j := C.row_eq' (x := fun _ : Unit => x) g fun _ => t
  rw [Frames.len_twist_sections t.le, ← t.1.length_eq (s := -1) (by simp)] at i
  refine le_of_mul_le_mul_left ?_ C.unit_pos
  rw [← mul_assoc, ← mul_assoc, ← j, ← rk_frame, ← C.size_smul g, mul_rotate]
  exact mul_le_mul_of_nonneg_right (by simpa [Frames.ideal, -size_smul, -Frames.List.length_perm] using! i) C.pos.le

theorem on_jets (v) {f : Matrix a b C.strict} (h : ∀ i j, f i j ∈ form w) {g : Laurent.Sym} (o : Lies C.sitesᶜ (g • f)) : letI := C.datum
    len (image (fun _ => Frames.jets C.Y (C.scaled (v + w)) (C.scaled v)) ((g • f).map C.value)) (ball C.θ) = C.unit * C.strictLen.len (fun _ => v) f ∧
      len (image (fun _ => lat (C.Y.gauss.jets (std _ (C.scaled (v + w))))) ((g • f).map C.value)) (ball C.θ) * C.θ = C.unit * vol m (v + w) * C.length C.θ (f.map (↑)) := by
  let := C.datum
  have t i j := C.takes (f := (g • f) i j) (C.smul_integral g (h i j)) ((o.apply i).apply j) (v := v) le_rfl
  obtain ⟨φ, bdd, ae, e⟩ := (Exact.matrix (v := C.Y.gauss) (E := std _ (C.scaled (v + w))) (.of fun i j => ⟨_, ⟨_, (t i j).1.1⟩, (t i j).2⟩)).1 C.θ
  have : C.Y.gauss.mean φ = C.length C.θ (f.map (↑)) := C.mean.congr_ae (g := fun y => slab C.θ (f.map (·.1 y))) <| by
    filter_upwards [ae, eventually_all.2 fun i => eventually_all.2 fun j => C.low_strict ((g • f) i j)] with y e l
    rw [← e, ← slab_sym_smul_eq g, slab_eq_len_image_ball (f := g • f.map (·.1 y)) fun i j => ((l i j).mono (s := -1) :), image_const, ← lat_top]; rfl
  constructor
  · change _ = C.unit * C.depth _ f
    rw [← C.depth_smul g, ← C.depth_eq (v := fun _ => v) (f := g • f) t]; exact Frames.len_jets (u := fun _ => C.scaled v) (f := (g • f).map Subtype.val) t le_rfl
  · rw [← this, ← rk_frame, mul_rotate C.θ, ← e, image_const]; rfl

theorem strictLen_rel (v) {f : Matrix a b C.strict} {r : Matrix c b C.strict} (h : ∀ i j, f.fromRows r i j ∈ form w) :
    C.strictLen.rel (fun _ => v) f r * C.θ ≤ vol m (v + w) * (C.length C.θ ((f.fromRows r).map (↑)) - C.length C.θ (r.map (↑))) := by
  let := C.datum
  obtain ⟨g, o⟩ := C.exists_clear (f.fromRows r)
  have i := C.on_jets v h o
  have j := C.on_jets v (f := r) (h <| .inr ·) (lies_pi.2 (o.apply <| .inr ·))
  have k := image_rel (θ := C.θ) (fun _ => Frames.jets_le C.Y (C.scaled (v + w)) (C.scaled v)) (fun _ => inf_le_right) ((g • f).map C.value) ((g • r).map C.value)
  rw [show Matrix.fromRows _ _ = (g • f.fromRows r).map C.value by ext1 i j; cases i <;> rfl, i.1, j.1] at k
  exact le_of_mul_le_mul_left (by rw [Len.rel]; linarith [i.2, j.2, mul_le_mul_of_nonneg_right k C.pos.le]) C.unit_pos

theorem solve_strict (w x v) (y : b → C.strict) : ∃ c ∈ form w, ∃ u : b → C.strict, (∀ j, u j ∈ form v) ∧ C.size C.θ (x * c - y ⬝ᵥ u).1 = 0 ∧
    vol m w + C.strictLen.row v y ≤ C.strictLen.len (Option.elim · w fun _ => v) (.of fun (_ : Unit) (j : Option b) => j.elim x y) + vol m w * (C.size C.θ c / C.θ) := by
  let := C.datum
  obtain ⟨g, o⟩ := C.exists_clear (Matrix.of fun (_ : Unit) (j : Option b) => j.elim x y)
  obtain ⟨T, t⟩ := (C.eventually_takes (Option.elim · w fun _ => v) o).exists
  obtain ⟨c, u, hc, hu, z, l⟩ := Frames.solve (w := C.scaled w) (v := C.scaled v) (x := g • x.1) (y := (g • y · |>.1)) (t () none) (t () <| some ·) C.pos.le
  refine ⟨g⁻¹ • (⟨c, _, hc⟩ : C.strict), C.smul_integral _ hc, fun j => g⁻¹ • (⟨_, _, hu j⟩ : C.strict), fun j => C.smul_integral _ (hu j), ?_, le_of_mul_le_mul_left ?_ C.unit_pos⟩
  · rw [← C.size_smul g]; simpa [-size_smul, smul_sub, dotProduct, smul_sum] using! (C.Y.gauss.vanishes_iff_length z.1).1 z (-1)
  rw [mul_add, mul_add, ← mul_assoc, ← rk_frame, ← C.row_eq' (x := y) (v := fun _ => v) g (t () <| some ·), ← C.row_eq' (x := fun j : Option b => j.elim x y) g (t ())]
  refine l.trans_eq (congrArg₂ _ (congrArg (len · _) (Finset.sup_congr rfl (by rintro (_ | _) _ <;> rfl))) ?_)
  have := C.pos; rw [val_smul, size_smul]; field_simp; rfl

def exponent (i : Fin (m + 1)) (w : Width) (k : Fin 2) : Fin (m + 1) → NNReal := Pi.single i (C.scaled w k).toNNReal

theorem mono_exponent (i) (p : 0 ≤ w) : letI := C.datum; Divisor.mono Wall.coord (C.exponent i w) = ∑ k, .single (.coord k i) (C.scaled w k) :=
  let := C.datum; sum_congr rfl fun k _ => (Fintype.sum_eq_single i (by simp +contextual [exponent])).trans (by simp [exponent, show 0 ≤ C.scaled w k from C.scaled_nonneg p k])

theorem deg_exponent (i) (p : 0 ≤ w) : letI := C.datum; (Divisor.mono Wall.coord (C.exponent i w)).deg = C.scaled w := by
  let := C.datum; simp only [C.mono_exponent i p, map_sum, Divisor.deg_single, Wall.coord_side, univ_sum_single]

def IsMonomial (i : Fin (m + 1)) (w : Width) (x : C.strict) : Prop := letI := C.datum; 0 ≤ w ∧ ∃ z, C.Y.Inverse (std _ (C.scaled w) - .mono Wall.coord (C.exponent i w)) x z

theorem mem_integral {i x} : letI := C.datum; C.Y.Integral (std _ (C.scaled w) - .mono Wall.coord (C.exponent i w)) x → x ∈ C.integral w :=
  let := C.datum; fun h => Frames.integral_mono h (sub_le_self _ (Frames.mono_nonneg _)) (by simp [Frames.height_mono])

theorem rest_eq {i : b → _} {w : b → _} {x : b → C.strict} (h : ∀ j, C.IsMonomial (i j) (w j) (x j)) (v) : letI := C.datum
    C.θ * rk (univ.sup fun j => C.Y.part (std _ (C.scaled v)) (.mono Wall.coord (C.exponent (i j) (w j)))) = C.unit * (vol m v - C.strictLen.rest w x v) := by
  let := C.datum
  obtain ⟨g, o⟩ := C.exists_clear x
  have t j := C.takes (f := g • x j) (v := v - w j) (u := v) (C.smul_integral g (C.mem_integral (h j).2.choose_spec.1)) (o.apply j)
  rw [Len.rest, sub_sub_cancel, ← C.row_eq' g t, Frames.ideal_monomials (e := fun j => C.exponent (i j) (w j)) (fun j => ⟨_, by
    convert (h j).2.choose_spec.perm g using 1; simp⟩) (t · |>.2) fun j => by simp [C.deg_exponent _ (h j).1], len_lat_ball _ C.pos.le]

def monomials : C.strictLen.Monomials := letI := C.datum
  { Is := C.IsMonomial
    nef h := h.1
    mem h := C.mem_integral h.2.choose_spec.1
    smul g h := ⟨h.1, _, h.2.choose_spec.perm g⟩
    one p := ⟨p, 1, by rw [C.mono_exponent _ p, ← Divisor.std_apply, sub_self]; constructor <;> simp [Filling.Forms.Integral.one]⟩
    out i w p :=
      have ⟨x, z, h, _⟩ := C.Y.exists_unit (D := std _ (C.scaled w) - .mono Wall.coord (C.exponent i w)) (by simp [C.deg_exponent _ p]) Set.countable_empty
      ⟨⟨x, _, C.mem_integral h.1⟩, p, z, h⟩
    rest {k i w x} h p := funext fun v => by
      suffices ∀ D v, D.deg = C.scaled v → C.θ * rk (univ.sup fun j => C.Y.part D (.mono Wall.coord (C.exponent (i j) (w j)))) = C.unit * (vol m v - drop m (.ofFn w) v) by
        simpa [C.unit_pos.ne'] using (C.rest_eq h v).symm.trans (this _ v (by simp))
      replace h j := (h j).1; clear x v
      induction k with
      | zero => simp [drop]
      | succ k ih =>
        intro D v e
        replace ih := ih (i := (i ·.succ)) (w := (w ·.succ)) (p.comp_of_injective (Fin.succ_injective _)) (h ·.succ)
        have d : (D - .mono Wall.coord (C.exponent (i 0) (w 0))).deg = C.scaled (v - w 0) := by simp [e, C.deg_exponent _ (h 0)]
        have r := congr(C.θ * $(Frames.rk_parts (Y := C.Y) univ (fun j : Fin k => C.exponent (i j.succ) (w j.succ)) (c := C.exponent (i 0) (w 0)) (fun j _ => by
          funext s l; simp only [Pi.sup_apply, Pi.add_apply, exponent, Pi.single_apply]; split_ifs with a b <;> try (simp; done)
          rcases mul_eq_zero.1 (congrFun (p j.succ_ne_zero (a.symm.trans b)) (C.swap s)) with e | e <;> simp [scaled_apply, e]) D))
        have f := C.rk_frame (v - w 0)
        rw [C.Y.rk_frame, Divisor.volume_congr ((Divisor.deg_std _).trans d.symm), ← C.Y.rk_frame] at f
        rw [Fin.univ_succ, sup_cons, sup_map, List.ofFn_succ]
        change C.θ * rk (_ ⊔ univ.sup fun j : Fin k => C.Y.part D (.mono Wall.coord (C.exponent (i j.succ) (w j.succ)))) = _ * (_ - (drop m _ _ - drop m _ _))
        linarith [ih D v e, ih _ _ d]
    full {s t x v} h l := by
      have e := C.rest_eq h v
      have q i : Divisor.mono Wall.coord (C.exponent i (Pi.single s (t i))) = .single (.coord (C.swap.symm s) i) (C.scale (C.swap.symm s) * t i) := by
        rw [C.mono_exponent _ (h i).1, Fintype.sum_eq_single (C.swap.symm s)] <;> simp +contextual [scaled_apply, Equiv.eq_symm_apply]
      simp only [q] at e
      rw [← C.Y.graded.frame_eq (fun _ => rfl) (fun i => mul_nonneg (C.scale_pos _).le (Pi.single_nonneg.1 (h i).1))
        (by simpa [scaled_apply, ← mul_sum, C.scale_pos]), rk_frame] at e
      linarith [mul_left_cancel₀ C.unit_pos.ne' e] }

end ChartWithDepth
end SteinbergForms.Canonical.Forms

import Gln.GaussianModel.QuaternionForms.GlobalCurve.Cover.RiemannRochTheorems
import Gln.GaussianModel.QuaternionForms.Specialisation.Points.Results

noncomputable section
namespace QuaternionForms.Global.Export.Hidden
open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Integers Lin.Sub
open GaussianFoundations.Sheaf (sheaf sat)
open GaussianFoundations.Places (val Fib)
variable {Λ : Lin} [World Λ] {Θ : Theta Λ} {Z : GaussianFoundations.Flow} {N : Integers.Cover Θ Z} {M : Model N} {ι κ : Type} [Finite ι] [Finite κ]
  {L : Type} [CField L] {φ : OpsIn L Λ} {α : Translations L Z} {X : Λ.Sub κ}

abbrev coord (i : ι) : Mat ι Unit := .pull fun _ => i

theorem mem_coord {Ω : Lin} {X : Ω.Sub ι} {i y} : y ∈ X.map (coord i) ↔ ∃ x ∈ X, x i = y () := by simp [unit_fun_eq]

theorem coord_le {Y : Λ.Sub ι} (b : Bdl X) (h : κ → ι) (l : ∀ y ∈ Y, (fun i => y (h i)) ∈ X) (i) :
    (sheaf Y).map (coord (h i)) ≤ (sheaf X).map (coord i) := fun _ m => by
  have : sheaf Y ≤ (sheaf X).comap (.pull h) := by rw [← Sheaf.sheaf_comap _ b]; exact Sheaf.sheaf_mono (Bdl.comap b) fun y m => by simpa using l y m
  obtain ⟨y, m, e⟩ := mem_coord.1 m
  exact mem_coord.2 ⟨_, this m, by simpa⟩

variable (φ) in
def Regular (a : L) : Prop := ∀ v : Λ.Place, ∃ b, HasValue (val v) (φ a) b

theorem val_col {u : ι → L} (r : ∀ i, Regular φ (u i)) {i} (e : u i = 1) (v) : (val v (col φ u)).map (coord i) = ⊤ := top_unique fun y _ => by
  choose b h using fun i => r i v
  have := Fintype.ofFinite ι
  refine mem_coord.2 ⟨_, HasValue.matrix (X := ⊤) (fun i (_ : Unit) => h i) (fun m _ => mem_col.2 ⟨m (), by simp⟩) y (by simp), ?_⟩
  simp [show b i = 1 from (h i).unique (by simpa [e] using .one)]

variable (p : φ.PresentsCover N α)
include p

theorem exists_values (v : Λ.Place) : ∃ (e : Entire L →+* Op (Fib v)) (τ : RankType (Entire L)), ∀ a : Entire L, HasValue (val v) (φ a) (e a) ∧ τ.rank a = ‖e a‖ := by
  obtain ⟨E, _, z, ψ, h, -⟩ := Special.exists_of_point φ ⟨val v, Places.val_perm v⟩ fun c m =>
    HasValue.exists_iff.2 (by simp [← Places.val_comap v _ (p.mem_consts.1 m)])
  exact ⟨ψ.toRingHom.comp z.hom.toRingHom, z.tp, fun a => ⟨(h _ _).2 (by simp), by simp⟩⟩

theorem regular_entire {a : L} (m : a ∈ entire L) : Regular φ a := fun v => let ⟨_, _, h⟩ := exists_values p v; ⟨_, (h (.mk a m)).1⟩

variable [Large Λ]

theorem exists_range {Y : Λ.Sub Unit} (y : N.field Y) :
    ∃ (a : Entire L) (e : Const L), (φ a).range = Y ∧ a * a = a ∧ (a * e : L) = a ∧ (e * a : L) = e := by
  obtain ⟨q, m, f⟩ := p.onto.exists_idem y
  obtain ⟨a, n, k, ⟨c, d⟩, e, o, l, r⟩ := exists_entire_idem (q () ())
  refine ⟨.mk a n, .mk e o, ?_, CSubring.Ty.ext (show a * a = a by grind), l, r⟩
  ext x; rw [Op.mem_range]
  refine ⟨fun ⟨t, h⟩ => ?_, fun h => ⟨x (), ?_⟩⟩
  · convert m () (φ c t); simp [← h, d]
  · have := f x h (); simp only [Finset.univ_unique, Finset.sum_singleton] at this
    rw [← this, ← Op.mul_apply, ← map_mul]; simp [k]

theorem exists_good_col (g : M.Good X) {i} (t : X.map (coord i) = ⊤) : ∃ u, M.Good (col φ u) ∧ col φ u ≤ X ∧ u i = 1 := by
  classical
  have := Fintype.ofFinite κ
  have cut (s : Finset κ) : ∃ Y ≤ X, M.Good Y ∧ Y.map (coord i) = ⊤ ∧ ∀ y ∈ Y, y i = 0 → ∀ j ∈ s, y j = 0 := by
    induction s using Finset.induction with
    | empty => exact ⟨X, le_rfl, g, t, by simp⟩
    | insert j s _ ih =>
      obtain ⟨Y, l, g, t, z⟩ := ih
      obtain ⟨a, e, r, -, ae, ea⟩ := exists_range p (Y := (Y ⊓ ker (coord i)).map (coord j)) (by have := g.field; in_class)
      have ea m : φ e (φ a m) = φ e m := by rw [← Op.mul_apply, ← map_mul, ea]
      have n : Neutral ((φ e).ker.comap (coord j)) := Neutral.comap (Neutral.comap (p.mem_consts.1 e.mem))
      refine ⟨_, inf_le_left.trans l, g.inf (M.good_neutral n), top_unique fun x m => ?_, fun y m o => ?_⟩
      · obtain ⟨y, m, f⟩ := mem_coord.1 (t.ge m)
        obtain ⟨w, k, d⟩ := mem_coord.1 (r.le (x := fun _ => φ a (y j)) (by simp))
        have : w i = 0 := by simpa [unit_fun_eq] using k.2
        exact mem_coord.2 ⟨y - w, ⟨sub_mem (H := Y) m k.1, by simp [d, ea]⟩, by simp [this, f]⟩
      · refine Finset.forall_mem_insert .. |>.2 ⟨?_, z y m.1 o⟩
        obtain ⟨w, k⟩ := Op.mem_range.1 (r.ge (x := fun _ => y j) (mem_coord.2 ⟨y, ⟨m.1, by simp [unit_fun_eq, o]⟩, rfl⟩))
        have : φ e w = 0 := by simpa [← k, ea] using m.2
        rw [← k, ← ae]; simp [this]
  obtain ⟨Y, l, g, t, z⟩ := cut .univ
  obtain ⟨u, m, e⟩ := (p.onto.mem_vecs_map g.field (coord i) (u := fun _ => 1)).1 (by simp [t])
  replace e : u i = 1 := by simpa [unit_fun_eq] using e
  obtain rfl : col φ u = Y := (col_le.2 m).antisymm fun y k => mem_col.2 ⟨y i, fun j => sub_eq_zero.1 (z _ (sub_mem (m (y i)) k) (by simp [e]) j (by simp))⟩
  exact ⟨u, g, l, e⟩

omit [Large Λ] p [Finite κ] in
theorem exists_entire_column [Fintype κ] {u : κ → L} {i} (h : u i = 1) :
    ∃ c : κ → Const L, IsUnit (∑ j, c j * u j) ∧ ∀ j, ∃ x ∈ entire L, u j = x * ∑ j, c j * u j := by
  classical
  suffices ∀ s : Finset κ, ∃ c : κ → Const L, IsUnit (∑ j, c j * u j) ∧ ∀ j ∈ s, ∃ x ∈ entire L, u j = x * ∑ j, c j * u j by simpa using this .univ
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨fun j => if j = i then 1 else 0, by simp [apply_ite, h]⟩
  | insert j s _ ih =>
    obtain ⟨c, ⟨d, e⟩, k⟩ := ih
    obtain ⟨γ, g, ρ, m, r⟩ := resolves_entire L (u j * ↑d⁻¹)
    have r' := mul_eq_one_comm.1 r
    refine ⟨fun l => (if l = j then 1 else 0) - .mk γ g * c l, ?_⟩
    rw [show ∑ l, (((if l = j then 1 else 0) - .mk γ g * c l : Const L) : L) * u l = (u j * ↑d⁻¹ - γ) * d by
      simp [sub_mul, mul_assoc, ← Finset.mul_sum, ← e, apply_ite (fun x : Const L => (x : L))]]
    refine ⟨.mul ⟨⟨_, _, r, r'⟩, rfl⟩ d.isUnit, Finset.forall_mem_insert .. |>.2 ⟨⟨1 + γ * ρ, add_mem (one_mem _) (mul_mem ((entire L).const_mem g) m), ?_⟩, fun l n => ?_⟩⟩
    · rw [add_mul, mul_assoc, ← mul_assoc ρ, r']; simp [sub_mul]
    · obtain ⟨x, n, f⟩ := k l n
      exact ⟨x * ρ, mul_mem n m, by rw [mul_assoc, ← mul_assoc ρ, r', f, e, one_mul]⟩

theorem exists_operator {I : Λ.Sheaf Unit} (h : M.presented I) (t : sat I = ⊤) : ∃ (κ : Type) (_ : Finite κ) (x : κ → L) (i j : κ),
    M.Good (col φ x) ∧ (∀ l, x l ∈ entire L) ∧ x i = 1 ∧ IsUnit (x j) ∧ (sheaf (col φ x)).map (coord j) ≤ I := by
  obtain ⟨κ, _, X, i, g, t, l⟩ : ∃ (κ : Type) (_ : Finite κ) (X : Λ.Sub κ) (i : κ), M.Good X ∧ X.map (coord i) = ⊤ ∧ (sheaf X).map (coord i) ≤ I := by
    obtain ⟨κ, _, X, f, g, rfl⟩ := h
    have e {Ω : Lin} (X : Ω.Sub κ) : (X.comap .fst ⊓ ker (f.comp .fst - .snd)).map (coord (.inr ())) = X.map f := by
      ext y; rw [mem_coord]
      refine ⟨fun ⟨x, m, e⟩ => ⟨_, m.1, ?_⟩, fun ⟨x, m, e⟩ => ⟨Sum.elim x y, by simp_all, rfl⟩⟩
      simpa [unit_fun_eq, sub_eq_zero, e] using m.2
    refine ⟨_, _, X.comap .fst ⊓ ker (f.comp .fst - .snd), .inr (), (g.comap _).inf (M.good_neutral (by in_class)), ?_, ?_⟩
    · simpa [e, Sheaf.sat_sheaf g.bdl] using t
    · rw [Sheaf.sheaf_inf (Bdl.comap g.bdl) (by in_class), Sheaf.sheaf_comap _ g.bdl, Sheaf.sheaf_ker, e]
  have := Fintype.ofFinite κ
  obtain ⟨u, g', k, o⟩ := exists_good_col p g t
  obtain ⟨c, ⟨d, e⟩, q⟩ := exists_entire_column o
  choose x m f using q
  simp only [← e] at f
  have f' j : x j = u j * ↑d⁻¹ := by simp [f]
  have s : col φ (Option.elim · 1 x) = (col φ u).comap (.pull some) ⊓ Op.null fun (_ : Unit) (j : Option κ) => φ (j.elim (-1) c : Const L) := by
    have e m : ∑ j, φ (c j) (φ (u j) m) = φ d m := by simp [e]
    ext y; simp only [mem_inf, mem_comap, mem_col, Op.mem_null, Option.forall, Fintype.sum_option, Mat.pull_app, Option.elim]
    constructor
    · rintro ⟨m, a, b⟩
      refine ⟨⟨φ ↑d⁻¹ m, by simp [← b, f']⟩, ?_⟩
      simp only [← a, ← b, f', map_mul, Op.mul_apply, e]; rw [← Op.mul_apply (x := φ d), ← map_mul]; simp
    · rintro ⟨⟨m, a⟩, b⟩
      exact ⟨φ d m, Eq.symm (by simpa [← a, e, neg_add_eq_zero] using b), by simp [← a, f]⟩
  refine ⟨_, _, (Option.elim · 1 x), none, some i, ?_, by simpa [Option.forall], rfl, by simp [f', o], (coord_le g.bdl some (fun y m => ?_) i).trans l⟩
  · exact s ▸ (g'.comap _).inf (M.good_neutral (Op.null_mem fun _ _ => p.mem_consts.1 (Const.mem _)))
  · exact k (by simpa using (s.le m).1)

end QuaternionForms.Global.Export.Hidden

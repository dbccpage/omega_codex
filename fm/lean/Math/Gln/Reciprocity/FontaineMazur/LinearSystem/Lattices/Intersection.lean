import Gln.Reciprocity.FontaineMazur.LinearSystem.Lattices.PresentationClasses

noncomputable section

open MetricLattice ValuedModule Matrix

namespace FontaineMazurTheory.System.Loc

open Presentation (Maps unit)

variable {Λ : DepthSpace} {M : System Λ} {ι : Type} [Fintype ι] (T : ι → M.finiteSub) (δ : ι → Λ) (i₀ : ι)

abbrev tuples : M.Presentation := ⟨δ, M.spread (T ·) ⊤, selectionMatrix ℚ fun _ => i₀,
  FinDeg.top.mapSup _ (FinDeg.pi fun i => (T i).2)⟩

variable {T i₀} (bot : T i₀ = ⊥)

theorem exists_maps {Y : M.Loc} {Q : ι → M.Presentation} (h : ∀ i, Y ≤ mk (Q i)) :
    ∃ P, mk P = Y ∧ ∀ i, P.Maps (Q i) := by
  suffices ∀ s : Finset ι, ∃ P, mk P = Y ∧ ∀ i ∈ s, P.Maps (Q i) by simpa using this .univ
  intro s
  induction s using Finset.cons_induction with
  | empty => simpa using mk_surjective Y
  | cons i s _ ih =>
    obtain ⟨P, rfl, maps⟩ := ih
    obtain ⟨P', iso, m⟩ := h i
    exact ⟨P', (mk_le_mk iso.maps).antisymm iso.ge,
      (Finset.forall_mem_cons _ _).2 ⟨m, fun j hj => iso.maps.trans (maps j hj)⟩⟩

include bot

theorem mem_spread {S x} :
    x ∈ M.spread (T ·) S ↔ (fun _ => x i₀) ∈ S ∧ ∀ i, (fun _ => x i₀ - x i) ∈ (T i).1 := by
  have ones (s : Unit → M.Carrier) : (Matrix.of fun (_ : ι) _ => (1 : ℚ)).onTuples _ s = fun _ => s () := by
    ext; simp [onTuples_apply]
  simp only [spread, Sub.mem_mapSup, ones, Sub.mem_box, ← Sub.mem_toSubmodule]
  constructor
  · rintro ⟨s, hs, t, ht, rfl⟩
    have zero : t i₀ = 0 := by simpa [bot] using ht i₀
    simpa [zero, ht] using hs
  · exact fun ⟨hs, ht⟩ => ⟨fun _ => x i₀, hs, fun i => -(x i₀ - x i), fun i => neg_mem (ht i), by ext; simp⟩

theorem deg_restrict_tuples (S : M.finiteSub) :
    deg (restrict S (mk (tuples T δ i₀))) = M.deg δ (M.spread (T ·) S) - M.deg δ (M.spread (T ·) ⊥) := by
  have (S : M.Sub Unit) : (tuples T δ i₀).source.infComap (tuples T δ i₀).row S = M.spread (T ·) S := by
    ext x; simp [mem_spread bot, Function.comp_def, and_comm]
  rw [← this S, ← this ⊥]
  exact Presentation.deg_restrict ..

theorem le_tuples {Y Z : M.Loc} (h : ∀ i, Y ≤ restrict (T i) Z ⊔ (δ i +ᵥ o M)) : Y ≤ mk (tuples T δ i₀) := by
  obtain ⟨Q, rfl⟩ := mk_surjective Z
  obtain ⟨P, rfl, maps⟩ := exists_maps (Q := fun i => (Q.restrict (T i)).sum ((unit M).shift (δ i))) h
  choose t ht maps using maps
  let s : Matrix ι P.ι ℚ := .of fun i => t i (.inr ())
  refine mk_le_mk ⟨s, fun i j ne => by simpa using ht i (.inr ()) j ne, fun x hx => ?_⟩
  have key (i : ι) : (fun _ => P.row.onTuples _ x () - s.onTuples _ x i) ∈ (T i).1 := by
    obtain ⟨mem, eq⟩ := maps i x hx
    have : s.onTuples _ x i = (t i).onTuples _ x (.inr ()) := by simp [onTuples_apply, s]
    convert (Sub.mem_infComap.1 (Sub.mem_directSum.1 mem).1).2
    simp [← eq, this, onTuples_fromCols]
  have eq : P.row.onTuples _ x () = s.onTuples _ x i₀ := by simpa [bot, funext_iff, sub_eq_zero] using key i₀
  exact ⟨(mem_spread bot).2 ⟨Sub.mem_top _, eq ▸ key⟩, funext fun _ => by simp [eq]⟩

variable {δ} in
theorem inf_eq_tuples (le : ∀ i, δ i ≤ δ i₀) :
    (Finset.univ.inf' ⟨i₀, Finset.mem_univ _⟩ fun i => restrict (T i) (δ i₀ +ᵥ o M) ⊔ (δ i +ᵥ o M)) =
      mk (tuples T δ i₀) := by
  refine (le_tuples δ bot (Z := δ i₀ +ᵥ o M) fun i => Finset.inf'_le _ (Finset.mem_univ i)).antisymm
    (Finset.le_inf' _ _ fun i _ => ?_)
  let pick (i : ι) : Matrix Unit ι ℚ := selectionMatrix ℚ fun _ => i
  have sub (x : ι → M.Carrier) : (pick i₀ - pick i).onTuples _ x = fun _ => x i₀ - x i := by
    trans (pick i₀).onTuples _ x - (pick i).onTuples _ x
    · ext; simp [onTuples_apply, sub_smul]
    · ext; simp [pick]
  refine mk_le_mk (Q := (((unit M).shift (δ i₀)).restrict (T i)).sum ((unit M).shift (δ i)))
    ⟨fromRows (pick i₀ - pick i) (pick i), ?_, fun x hx => ?_⟩
  · rintro (k | k) j ne
    · simpa using le j
    · simpa using Presentation.respects_select (δ := δ) (e := fun _ : Unit => i) (fun _ => le_rfl) k j ne
  · simp only [onTuples_fromRows, onTuples_fromCols, sub]
    simpa [pick, funext_iff] using ((mem_spread bot).1 hx).2 i

variable {δ} in
theorem deg_restrict_inf (le : ∀ i, δ i ≤ δ i₀) (S : M.finiteSub) :
    deg (restrict S (Finset.univ.inf' ⟨i₀, Finset.mem_univ _⟩ fun i =>
      restrict (T i) (δ i₀ +ᵥ o M) ⊔ (δ i +ᵥ o M))) - deg (restrict S (o M)) =
      (M.deg δ (M.spread (T ·) S) - M.deg 0 (M.spread (T ·) S)) -
        (M.deg δ (M.spread (T ·) ⊥) - M.deg 0 (M.spread (T ·) ⊥)) := by
  have : o M = mk (tuples T 0 i₀) := (Finset.inf'_const ⟨i₀, Finset.mem_univ _⟩ (o M)).symm.trans
    (by simpa [restrict_le, -Finset.inf'_const] using inf_eq_tuples (δ := 0) bot fun _ => le_rfl)
  rw [inf_eq_tuples bot le, this, deg_restrict_tuples _ bot, deg_restrict_tuples _ bot]
  ring

omit bot

theorem inf_vadd_o (neutral : M.IsNeutral) (meet : M.TwistsMeet) (δ δ' : Λ) :
    (δ ⊓ δ') +ᵥ o M = (δ +ᵥ o M) ⊓ (δ' +ᵥ o M) := by
  refine eq_of_deg_le (le_inf (vadd_le_vadd inf_le_left _) (vadd_le_vadd inf_le_right _)) (by simp) ?_
  let η : Bool → Λ := (cond · δ δ')
  have le := le_tuples (T := fun _ => ⊥) (i₀ := true) η rfl (Y := (δ +ᵥ o M) ⊓ (δ' +ᵥ o M)) (Z := o M) <| by
    rintro (_ | _)
    exacts [le_sup_of_le_right inf_le_right, le_sup_of_le_right inf_le_left]
  refine (deg_le le ((OrderHomClass.mono span le).antisymm (by simp))).trans ?_
  rw [← restrict_of_le (Y := mk _) le_top, deg_restrict_tuples _ rfl, deg_vadd, deg_o neutral]
  have nonpos := deg_nonpos (tuples (M := M) (fun _ => ⊥) η true).finDeg
  have zero : M.spread (fun _ : Bool => ⊥) ⊥ = ⊥ := by simp [spread, Sub.mapSup_eq, Sub.box]
  have := (sub_le_sub_left nonpos _).trans (meet η)
  simpa [zero, val_finiteSub, η] using this

theorem inf_vadd (mult : M.IsMultiplicative) (meet : M.TwistsMeet) (δ δ' : Λ) (Y : M.Loc) :
    (δ ⊓ δ') +ᵥ Y = (δ +ᵥ Y) ⊓ (δ' +ᵥ Y) := by
  refine eq_of_deg_le (le_inf (vadd_le_vadd inf_le_left _) (vadd_le_vadd inf_le_right _)) (by simp) (ge_of_eq ?_)
  simpa only [inf_mul, vadd_mul, o_mul, ← act_vadd, ← map_inf, deg_act] using
    congr(deg (mul mult $(inf_vadd_o mult.isNeutral meet δ δ') Y))

end FontaineMazurTheory.System.Loc

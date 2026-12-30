import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.FibreSquare.FibrePower

noncomputable section
namespace FormsAsCovers.Summit.Square
open GaussianFoundations Grand FormsAsCovers.Powers FormsAsCovers.Period GaussianTensorProducts.Product.Transfer Finset
open FormsAsCovers.Graph (base)
open Over (Wide)
open scoped Grand.Volume

variable {L : Lin} [World L] [Arith L] {n u N : ℕ} [HasField n] [NeZero n] {𝓖 : Grand.Setting L n} {𝓗 : Grand.Setting L (base n)} {S : Total.Surface L n}
  {T : Total.Core 𝓖 𝓗 S} (full : T.IsFull) (e : N = 2 + (u + 1) * (2 * frank n - 2))

theorem flat {b} (p : IsFree b) (i : Fin (u + 1)) (x) : (source full e).numbers.num (Chow.map (units 𝓖 𝓗 S i) (Chow.map (basic n) b) ^ 3 * x) = 0 := by
  let g (b : Bool) : Index u := .at' i (bif b then none else some false)
  let 𝓑 : Compositum (fun b => kinds 𝓖 𝓗 S u (g b)) _ := Shtuka.Base.total (parts full u <| g ·)
  obtain ⟨𝓢⟩ : Nonempty (𝓑.smallness.Stable Variety.late (𝓑.ruler fun b => T.count.R (g b).1)) := inferInstance
  have two : ∀ b, (kinds 𝓖 𝓗 S u (g b)).d = 2 | true | false => rfl
  have dim : 𝓢.D = (2 : ℕ) := ((Compositum.dim_le_total (𝓚 := 𝓑) (fun b => (parts full u (g b)).legs) 𝓢).trans (by simp only [two]; simp)).antisymm
    (Shtuka.le_dim (fun b => (parts full u (g b)).sharp) 𝓢 true (exists_const full _))
  have := (covers_link (g := g) (𝓑 := 𝓑) (𝓚 := (source full e).𝓚) ⟨.id _, id, fun _ _ _ _ => rfl⟩ 𝓢 (source full e).𝓢 (fun _ _ _ => rfl) dim (source full e).dim two_pos
    (by omega)).vanish (p.map (((AddMonoidHom.single (fun b => (kinds 𝓖 𝓗 S u (g b)).E) false).comp (-.id (Exponent (base n)))).coprod
      ((AddMonoidHom.single (fun b => (kinds 𝓖 𝓗 S u (g b)).E) true).comp (-.inr (Fin 2 → ℚ) (ℕ →₀ ℝ))))) x
  rw [Square.map_map] at this ⊢
  refine .trans (congrArg (fun f => (source full e).numbers.num (Chow.map f b ^ 3 * x)) (AddMonoidHom.ext fun φ => ?_)) this
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.coprod_apply, exponent_basic, map_add]
  exact congrArg₂ _ ((copyExponentMap_single ..).trans (expMap_single (𝓕 := kinds 𝓖 𝓗 S u) (g := g) false _).symm)
    ((copyExponentMap_single ..).trans (expMap_single (𝓕 := kinds 𝓖 𝓗 S u) (g := g) true _).symm)

variable (T) in
def ruler (b) := Chow.map (.single (fun j => (Over.factors 𝓖 𝓗 S.factor j).E) b) (Chow.of (T.count.R b).Q)

theorem free_ruler (b) : IsFree (ruler T b) := (free_of (T.count.R b).polytope).map _

theorem ruler_pos (i : Fin (u + 1)) :
    0 < (source full e).numbers.num (Chow.map (expo 𝓖 𝓗 S i) (ruler T (some false)) ^ 2 * ∏ j, Chow.map (expo 𝓖 𝓗 S j) (∑ b, ruler T b) ^ (2 * frank n - 2)) := by
  have p := free_ruler (T := T)
  have eq (i : Fin (u + 1)) (b) : Chow.map (.single (fun j => (kinds 𝓖 𝓗 S u j).E) (.at' i b)) (Chow.of (T.count.R b).Q) = Chow.map (expo 𝓖 𝓗 S i) (ruler T b) :=
    .trans (congrArg (Chow.map · _) (AddMonoidHom.ext (copyExponentMap_single i b)).symm) (Square.map_map (expo 𝓖 𝓗 S i) (.single _ b) _).symm
  refine pos_prod (covers full e) (by have := T.rank; omega) (p (some false)) (.sum p) (fun j => ?_) ?_
  · simp only [ruler, Square.map_map]; exact congrArg (Chow.map · _) (AddMonoidHom.ext (expo_single_eq_of_ne (𝓖 := 𝓖) (𝓗 := 𝓗) (S := S) (b := some false) j i (by simp)))
  refine (lead_pos (source full e).𝓚 (source full e).𝓢 (source full e).dim (i := .at' i (some false)) two_pos e ((expected full u).hasBase rfl)).trans_le ?_
  rw [show (kinds 𝓖 𝓗 S u (.at' i (some false))).d = 2 from rfl, eq, Fintype.card_fin]
  simp only [sq, mul_assoc]
  refine ((p _).map _).mul_le _ ((Place.Under.refl ((p _).map _).nef).mul (.pow ?_ _))
  have (j : Index u) : Chow.map (.single (fun j => (kinds 𝓖 𝓗 S u j).E) j) (Chow.of (T.count.R j.1).Q) = Chow.map (expo 𝓖 𝓗 S j.copy) (ruler T j.1) :=
    .trans (congrArg (fun j : Index u => Chow.map (.single (fun j => (kinds 𝓖 𝓗 S u j).E) j) (Chow.of (T.count.R j.1).Q)) j.at_copy.symm) (eq ..)
  let g : Index u ↪ Fin (u + 1) × Option Bool := ⟨fun j => (j.copy, j.1), fun a b k => by rw [Prod.mk.injEq] at k; rw [← a.at_copy, k.1, k.2, b.at_copy]⟩
  simp only [map_sum]
  rw [Fintype.sum_congr _ _ this, ← Fintype.sum_prod_type', ← sum_add_sum_compl (univ.map g), sum_map]
  exact .left (sum_mem fun _ _ => ((p _).map _).nef) (sum_mem fun _ _ => ((p _).map _).nef)

theorem transfers_source {d} (dim : N = d + 1) : Transfers (source full e).numbers (source full e).numbers d (.id _) :=
  have := (source full e).algebra; transfers_compositum _ _ _ dim

theorem expo_mem_nullDivisorUnits (i : Fin (u + 1)) {v} (m : v ∈ Over.trivialUnits T.count.all) : expo 𝓖 𝓗 S i v ∈ Over.trivialUnits (source full e).numbers := by
  have := T.rank
  have dim : N = N - 1 + 1 := by omega
  exact ((transfers_source full e dim).of_leads ((covers full e i).leads_prod (by simp [e, add_one_mul]; omega) (free_ruler _) (.sum free_ruler)
    (ruler_pos full e i))).mem_trivialUnits (covers full e i).big Graph.Joined.two_mul_frank dim m

theorem sum_comp_single {I E' : Type} {E : I → Type} [∀ i, AddCommGroup (E i)] [AddCommGroup E'] [Fintype I] [DecidableEq I] (f : ∀ i, E i →+ E') (i) :
    (∑ j, (f j).comp (Pi.evalAddMonoidHom E j)).comp (.single E i) = f i :=
  AddMonoidHom.ext fun _ => (AddMonoidHom.finsetSum_apply ..).trans ((Fintype.sum_eq_single i (by simp +contextual)).trans (by simp))

theorem num_congr {E E' I : Type} [AddCommGroup E] [AddCommGroup E'] [Module ℚ E'] [Fintype I] [DecidableEq I] {Y : Numbers E' N} {f g : I → E →+ E'}
    (h : ∀ i v, f i v - g i v ∈ Over.trivialUnits Y) (i b A) (m : ℕ) :
    Y.num (Chow.map (f i) b ^ 2 * ∏ j, Chow.map (f j) A ^ m) = Y.num (Chow.map (g i) b ^ 2 * ∏ j, Chow.map (g j) A ^ m) := by
  let s (f : I → E →+ E') := ∑ j, (f j).comp (Pi.evalAddMonoidHom (fun _ => E) j)
  have k (f j) : (s f).comp (.single (fun _ => E) j) = f j := sum_comp_single ..
  have e := Over.comap_congr (Y := Y) (g := s f) (g' := s g) fun v => by
    simp only [s, AddMonoidHom.finsetSum_apply, ← sum_sub_distrib]; exact sum_mem fun j _ => h ..
  have := congrArg (·.num (Chow.map (.single (fun _ => E) i) b ^ 2 * ∏ j, Chow.map (.single (fun _ => E) j) A ^ m)) e
  simpa only [Numbers.comap_num, map_mul, map_pow, map_prod, Square.map_map, k] using this

variable (T) in
theorem exists_basic : ∃ b, IsFree b ∧ Chow.map (basic n) b = Chow.map (Total.back 𝓖 𝓗 S) (ruler T (some false)) := by
  have : (basic n).comp (-.inl ..) = (Total.back 𝓖 𝓗 S).comp (.single (fun j => (Over.factors 𝓖 𝓗 S.factor j).E) (some false)) := AddMonoidHom.ext fun ψ =>
    .symm ((congrArg (Total.back 𝓖 𝓗 S) (Over.exponents_right 𝓖 𝓗 S.factor (.inr ..) ψ).symm).trans ((Total.back_exponent _).trans (by simp [basic])))
  exact ⟨_, (free_of (E := Exponent (base n)) (T.count.R (some false)).polytope).map (-.inl ..), by rw [Square.map_map, this, ruler, Square.map_map]⟩

theorem exists_pos : ∃ b A, IsFree b ∧ IsFree A ∧ ∀ {u N} (e : N = 2 + (u + 1) * (2 * frank n - 2)) (i : Fin (u + 1)),
    0 < (source full e).numbers.num (Chow.map (units 𝓖 𝓗 S i) (Chow.map (basic n) b) ^ 2 * ∏ j, Chow.map (units 𝓖 𝓗 S j) A ^ (2 * frank n - 2)) := by
  obtain ⟨b, p, eq⟩ := exists_basic T
  refine ⟨b, _, p, (GaussianTensorProducts.Product.Transfer.IsFree.sum (s := univ) (free_ruler (T := T))).map (Total.back 𝓖 𝓗 S), fun e i => ?_⟩
  have := num_congr (Y := (source full e).numbers) (f := expo 𝓖 𝓗 S) (g := fun j => (units 𝓖 𝓗 S j).comp (Total.back 𝓖 𝓗 S))
    (fun j v => by simpa only [map_sub, AddMonoidHom.comp_apply] using expo_mem_nullDivisorUnits full e j (T.sub_back_mem v)) i (ruler T (some false)) (∑ b, ruler T b) (2 * frank n - 2)
  simp only [← Square.map_map _ (Total.back 𝓖 𝓗 S)] at this
  rw [eq, ← this]; exact ruler_pos full e i

theorem isProduct : IsProduct (source full e).numbers T.count.numbers (2 * frank n - 2) (basic n) (units 𝓖 𝓗 S) where
  dim := by have := T.rank; omega
  total := by simpa
  covers i := (covers full e i).comap _ ⟨_, free_of T.variety.polytope, T.variety.big⟩
  same i j z x := by simp only [Square.map_map, units_basic i j]
  flat := flat full e
  pos := let ⟨b, A, p, q, l⟩ := exists_pos full; ⟨b, A, p, q, l e⟩

end FormsAsCovers.Summit.Square

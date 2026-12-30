import Gln.GaussianModel.RankTwo.MainComponent.Diagonal.Vanishing

noncomputable section
namespace RankTwoForms.Component
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset Filter Topology Scale Run
open GaussianFoundations.Laurent (Op)

variable {K : Lin} [Tensor K] [ValuedField K] {P I : Type} {w : Weight P} {G : Grids K w} {𝒰 : Ultrafilter I} {N W : Fam K P I}
  {R : Run G 𝒰} {s : R.RowSet} {t : R.ColSet} {Y J J' : I → K.Mod Unit} {a a' b d k m x y z θ : ℝ}

namespace Run

theorem exists_row_near {E Z : ∀ j, (R.C j).ρ → G.Ω → K.Mod Unit}
    (h : ∀ c > 0, ∃ r : R.Row, (∀ᶠ j in R.l, r j ∈ s j) ∧ (R.row N).LenLe (fun j => E j (r j)) (fun j => Z j (r j)) c) :
    ∃ r : R.Row, (∀ᶠ j in R.l, r j ∈ s j) ∧ (fun j => E j (r j)) ≼[R.row N] fun j => Z j (r j) := by
  let good (j) := {r | r ∈ s j ∧ WithinEach (E j r) (Z j r)}
  let cost (j r) := G.mean fun ω => len (E j r ω) (Z j r ω)
  have (j : R.J) : ∃ r, ∀ r' ∈ good j, r ∈ good j ∧ cost j r ≤ cost j r' := (good j).eq_empty_or_nonempty.elim (fun e => by simp [e]) fun n =>
    (Set.exists_min_image _ (cost j) (Set.toFinite _) n).imp fun _ h r m => ⟨h.1, h.2 r m⟩
  choose r best using this
  have (ε) (e : 0 < ε) : ∀ᶠ j in R.l, r j ∈ good j ∧ cost j (r j) ≤ (0 + ε) * (R.row N).unit j := by
    obtain ⟨r', m, h⟩ := h _ (half_pos e)
    filter_upwards [m, h _ (half_pos e)] with j m h using (best j _ ⟨m, h.1⟩).imp_right (·.trans (h.2.trans_eq (by simp)))
  exact ⟨r, (this 1 one_pos).mono fun _ h => h.1.1, fun ε e => (this ε e).mono fun _ h => ⟨h.1.2, h.2⟩⟩

theorem exists_big (m : AtMost R.l s y) (m' : AtMost R.l t z) (p : 0 ≤ x) : ∃ S ≥ s, ∃ T ≥ t, R.Big S T x := by
  obtain ⟨S, -, n, k⟩ := exists_cols (R := R.swap) m p
  obtain ⟨T, -, n', k'⟩ := exists_cols m' p
  exact ⟨s ⊔ S, le_sup_left, t ⊔ T, le_sup_left, k.mono le_sup_right, k'.mono le_sup_right, _, _, m.sup (.of_le n), m'.sup (.of_le n')⟩

variable (R N Y k m) in
def Divides : Prop := ∃ (r : R.Row) (f : R.J → G.Ω → Op K) (t : R.ColSet) (u : ℝ), k ≤ u ∧ AtLeast R.l t u ∧ AtMost R.l t u ∧
  (∀ᶠ j in R.l, ∀ ω, (R.C j).IsEqn ω (r j) (f j ω) (t j) u) ∧ act f (R.of Y) ≼[R.row N] tw k (R.of N.lat) ⊔ R.van N (one r) ⊤ (u + m)

theorem act_le_level {r : R.Row} {f : R.J → G.Ω → Op K} {u T} (h : ∀ᶠ j in R.l, ∀ ω, (R.C j).IsEqn ω (r j) (f j ω) (t j) u) (l : Y ≤ N.lat) (i : k ≤ u) :
    act f (R.of Y) ≼[R.row N] R.of Y ⊓ R.van N (one r) T k := .of_eventually <| by
  filter_upwards [h, R.lies Y, R.on_ker N] with j h y o ω
  exact le_inf ((h ω).le y) (((opImage_mono (((l _).trans (lat_le_ball _)).trans (R.C j).ball_le_van)).trans ((h ω).raises (T := T j) o)).trans
    (Grid.van_mono _ subset_rfl subset_rfl (by simpa)))

end Run

theorem Grids.Negative.divides (h : G.Negative 𝒰 N W a a' b d) (diag : ∀ᶠ C in G.filter, ∀ ω, (C.cone ω).HasDiagonal) (alike : G.swap.Alike)
    (hY : G.Seen 𝒰 N Y k) (hJ : G.Seen 𝒰 W J (k + θ)) (hJ' : ∀ {S T x y}, AtMost R.l S x → AtMost R.l T y → R.of J' ≼[R.grid W] R.van W S T m)
    (l : Y ≤ J ⊔ J') (k₀ : 0 ≤ k) (θ₀ : 0 < θ) (m₀ : 0 ≤ m) (mb : k - b ≤ m) (neg : d + b + 2 * (m - k) + 19 * θ ≤ 0) :
    R.Divides N Y (k + θ) (m - 20 * θ) := by
  have := h.source.fst_nonneg; have := h.source.snd_nonneg; have := h.target.fst_nonneg
  obtain ⟨u, hu⟩ : ∃ u, u = m + b - k + 20 * θ := ⟨_, rfl⟩
  obtain ⟨s₀, -, ms₀, ls₀⟩ := (R.long_rows (k + θ)).exists_subset R.fine_rows (by linarith)
  obtain ⟨t₀, -, mt₀, lt₀⟩ := (R.long_cols (k + θ)).exists_subset R.fine_cols (by linarith)
  obtain ⟨t₁, d₁, mt₁, lt₁⟩ := exists_cols (x := 2 * u - 20 * θ) (.of_le mt₀) (by linarith)
  obtain ⟨s₂, ds, ms₂, ls₂⟩ := exists_cols (R := R.swap) (.of_le ms₀) θ₀.le
  obtain ⟨t₂, d₂, mt₂, lt₂⟩ := exists_cols (.of_le mt₀) θ₀.le
  obtain ⟨t₃, d₃, mt₃, lt₃⟩ := exists_cols (x := u + 9 * θ) (.sup (.of_le mt₀) (.of_le mt₂)) (by linarith)
  obtain ⟨S, iS, T, iT, B⟩ := exists_big (R := R) (x := k + u + m + a + a' + b) (.sup (.of_le ms₂) (.of_le ms₀)) (.sup (.of_le mt₁) (.of_le mt₀)) (by linarith)
  obtain ⟨_, _, bS, bT⟩ := B.bdd
  obtain ⟨f, F⟩ := Filter.skolem.1 <| (R.eventually (.of_forall fun _ => diag.and (G.fine θ₀))).mono fun j h =>
    Classical.skolem.1 fun ω => h.1 ω u θ h.2.1 h.2.2 _ (mt₁ j)
  let e := R.eqn s₀ t₀ (k + θ)
  have grid : act f (act e (R.of Y)) ≼[R.grid N] tw (k + θ) (R.of N.lat) ⊔ R.van N S T (k + (u + m)) := by
    have div {V Y x k'} (p : G.Plain 𝒰 V x b) (s : G.Seen 𝒰 V Y k') (_ : x ≤ a + a') (_ : k ≤ k') (i : k' ≤ k + θ) :
        act e (R.of Y) ≼[R.grid V] tw k' (R.of V.lat) ⊔ R.van V S T (k + θ + m) :=
      ((eqn_near ms₀ mt₀).inf (.of_le ((eqn_le_van ms₀ mt₀ (of_mono s.1)).trans (van_level i)))).trans
        (p.divisible alike s (by linarith) (by linarith) B.rows.weaken B.cols.weaken bT)
    have image := ((div h.target hJ (by linarith) (by linarith) le_rfl).sup ((((hJ' bS bT).act e).trans (eqn_van ms₀ mt₀)).mono le_rfl le_sup_right)).mono
      (Y' := act e (R.of Y)) (fun _ _ => (opImage_mono (l _)).trans opImage_sup.le) le_rfl
    have v {s t Θ} (h : act e (R.of Y) ≤ R.van N s t (k + Θ)) : tw (-k) (act e (R.of Y)) ≤ R.van N s t Θ := fun j ω => le_twist_iff.1 (by simpa using h j ω)
    refine ((h.pure_act (f := f) (u := u - θ) (Θ := θ + m) ⟨B.rows.weaken, B.cols.weaken, B.bdd⟩ (le_sup_right.trans iS) iT ls₀.weaken (lt₁.sup lt₀ d₁).weaken
      θ₀.le (by linarith) (F.mono fun _ F ω => ⟨(F ω).1, (F ω).2.1, (F ω).2.2.1⟩) ?_ ?_ (v (eqn_vanishes ms₀ mt₀ (of_mono hY.1) (.inl le_rfl)))
      (v (eqn_vanishes ms₀ mt₀ (of_mono hY.1) (.inr le_rfl))) (v (eqn_le_van ms₀ mt₀ (of_mono hY.1)))).tw k).mono ?_ (by rw [tw_sup_van, ← add_assoc (u - θ), sub_add_cancel])
    · simpa [tw_sup_van, add_assoc, show tw 0 (R.of N.lat) = R.of N.lat from funext₂ fun _ _ => twist_zero _] using (div h.source hY (by linarith) le_rfl (by linarith)).tw (-k)
    · simpa [tw_sup_van, add_assoc] using (h.unit image).tw (-k)
    · exact fun _ _ => by simp [tw, act, opImage_twist, twist_twist]
  have mg (j r) := (Axis.mass_mono (erase_subset r _)).trans (ms₂ j)
  let g (j r ω) := e j ω * ((R.C j).cone ω).eqn ((s₂ j).erase r) (t₂ j) θ
  obtain ⟨r, mem, row⟩ := exists_row_near (N := N) (s := s₂) (E := fun j r ω => opImage (f j ω) (opImage (g j r ω) (Y (R.i j))))
      (Z := fun j r ω => twist (k + θ) (N.lat (R.i j)) ⊔ (R.C j).van (N.ker (R.i j)) ω {r} (T j) (k + (u + m))) fun c p => by
    refine exists_row (E := fun j r ω => opImage (f j ω) (opImage (g j r ω) (Y (R.i j)))) h.source.rank_pos ls₂ θ₀.le ?_ (grid.mono le_rfl (le_zeros (le_sup_left.trans iS))) (mul_pos θ₀ p)
    filter_upwards [F, R.lies Y, R.on_ker N] with j F y o ω r _
    refine ⟨_, opImage_mono (opImage_comp.trans_le (opImage_mono (Grid.eqn_le _ (mg j r) (mt₂ j) y))), le_sup_left, fun r' i n => le_sup_of_le_right ?_⟩
    grw [opImage_comp, (R.C j).eqn_vanishes (mg j r) (mt₂ j) ((hY.1 _).trans (lat_le_ball _)) (.inl (singleton_subset_iff.2 (mem_erase.2 ⟨n, i⟩))),
      Grid.image_van _ o (Cone.isFunction _ (ms₀ j) (mt₀ j)), Grid.image_van _ o (F ω).1]
  have eg : ∀ᶠ j in R.l, ∀ ω, (R.C j).IsEqn ω (r j) (g j (r j) ω) ((t₀ ⊔ t₂) j) (k + θ + θ) :=
    mem.mono fun j i _ => (Grid.isEqn (ms₀ j) (mt₀ j) (disjoint_left.1 (ds j) i)).mul (Grid.isEqn (mg j _) (mt₂ j) (notMem_erase _ _))
  have ms₃ := mass_bot (R := R) (u := u + 9 * θ) (by linarith)
  have eqn := eg.mono fun j h ω => (Grid.isEqn (ms₃ j) (mt₃ j) (notMem_empty _)).mul (h ω)
  refine ⟨r, _, t₃ ⊔ (t₀ ⊔ t₂), _, by linarith, lt₃.sup (lt₀.sup lt₂ fun j => (d₂ j).symm) d₃, .sup (.of_le mt₃) (.sup (.of_le mt₀) (.of_le mt₂)), eqn, ?_⟩
  obtain ⟨q, Q⟩ := Filter.skolem.1 <| F.mono fun j F => Classical.skolem.1 fun ω => (F ω).2.2.2 (r j) _ (mt₃ j)
  let e' := R.eqn ⊥ t₃ (u + 9 * θ)
  let Z := tw (k + θ) (R.of N.lat) ⊔ R.van N (one r) T (k + (u + m))
  have main : act q Z ≼[R.row N] Z := .of_eventually <| by
    filter_upwards [Q, R.lies N.lat, R.on_ker N] with j Q y o ω
    exact opImage_sup.trans_le (sup_le_sup ((Q ω).1.image_le (Lies.twist y _)) (Grid.image_van _ o (Q ω).1))
  have rest : act (e' - q * f) (tw k (R.of N.lat) ⊔ R.van N (one r) T (k + (u + m))) ≼[R.row N] Z := .of_eventually <| by
    filter_upwards [F, Q, R.lies N.lat, R.on_ker N] with j F Q y o ω
    have E := ((R.C j).cone ω).isFunction (ms₃ j) (mt₃ j)
    refine opImage_sup.trans_le (sup_le ?_ (le_sup_of_le_right (opImage_le_iff.2 fun x i => ?_)))
    · refine (opImage_le_twist_sup (on_graph_sub E.on (Op.graph_mul .. ▸ Class.relComp _ (Q ω).1.on (F ω).1.on)) (by have := ((R.C j).cone ω).on_ker; sites)
        (Lies.twist y k) (Q ω).2).trans (sup_le_sup (by rw [twist_twist, add_comm]) ((R.C j).ker_le_van _))
    · have v {f} (h) := opImage_le_iff.1 ((R.C j).image_van (f := f) (ω := ω) (s := {r j}) (t := T j) (Θ := k + (u + m)) o h)
      simpa using! sub_mem (v E x i) (v (Q ω).1 _ (v (F ω).1 x i))
  have div := (act_le_level eg hY.1 (by linarith)).trans (h.source.divisible_row (Θ := k + (u + m)) hY k₀ (by linarith) r B.cols.weaken)
  refine .trans (Y := Z ⊓ R.of N.lat) (.inf ?_ ((act_le_level (T := T) eqn hY.1 le_rfl).mono le_rfl (inf_le_of_left_le (of_mono hY.1)))) ?_
  · exact (((row.act q).trans main).sup ((div.act _).trans rest)).mono
      (fun j ω => opImage_comp.trans_le ((opImage_le_sup_sub _ (q j ω * f j ω)).trans (sup_le_sup_right opImage_comp.le _))) le_rfl
  · rw [sup_inf_assoc_of_le (α := R.Mod) _ fun _ _ => twist_le _ (by linarith)]
    exact (Near.refl _).sup_sup ((h.source.near_row (T := ⊤) (Θ := k + (u + m)) r B.cols.weaken).mono (inf_comm ..).le van_level)

end RankTwoForms.Component

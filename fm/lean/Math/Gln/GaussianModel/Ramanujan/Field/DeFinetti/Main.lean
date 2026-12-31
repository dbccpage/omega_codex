import Gln.GaussianModel.Ramanujan.Field.DeFinetti.OverField

noncomputable section
namespace RamanujanBound
open GaussianFoundations GaussianFoundations.Laurent Filter Topology Function

variable {R G J : Type} [OpField R] [MulAction Laurent.Sym G] {l : Filter J} [l.NeBot] {N : J → Lin} [∀ i, Ranked (N i)]

theorem norm_mul_compl {e x y : R} (i : e * e = e) (a : Commute e x) (b : Commute e y) : ‖x * ((1 - e) * y)‖ = ‖x * y‖ - ‖x * (e * y)‖ := by
  have c := (a.mul_right b).eq
  rw [mul_sub_right_distrib, mul_sub, ← a.left_comm, one_mul, eq_sub_iff_add_eq']
  generalize x * y = z at c
  rw [← rank_add_of_blocks (e := e) (f := e) (by rw [← mul_assoc, i]) (by simp [mul_sub, ← mul_assoc, i]) (by rw [c, mul_assoc, i])
    (by simp [sub_mul, c, mul_assoc, i]), add_sub_cancel]

def signed {G A : Type} [Ring A] (e : G → A) : G ⊕ G → A := Sum.elim e (1 - e ·)

theorem commute_signed {G : Type} {e : G → R} {a : R} : ∀ {x}, Commute a (e (x.elim id id)) → Commute a (signed e x)
  | .inl _, h => h
  | .inr _, h => (Commute.one_right _).sub_right h

theorem tendsto_signed {G : Type} {l : Filter J} {supp : G → Finset Site} {e : J → G → R} {r : G → ℝ} (idem : ∀ x, ∀ᶠ i in l, e i x * e i x = e i x)
    (comm : ∀ x y, Disjoint (supp x) (supp y) → ∀ᶠ i in l, Commute (e i x) (e i y))
    (indep : ∀ s : List G, s.Pairwise (Disjoint on supp) → Tendsto (fun i => ‖(s.map (e i)).prod‖) l (𝓝 (s.map r).prod))
    (s : List (G ⊕ G)) (u : List G) (d : (u ++ s.map (Sum.elim id id)).Pairwise (Disjoint on supp)) :
    Tendsto (fun i => ‖(u.map (e i)).prod * (s.map (1 - signed (e i) ·)).prod‖) l (𝓝 ((u.map r).prod * (s.map (1 - signed r ·)).prod)) := by
  induction s generalizing u with
  | nil => simpa using indep u (by simpa using d)
  | cons x s h =>
    have t := h (u ++ [x.elim id id]) (by simpa using d)
    obtain x | x := x; swap; simpa [signed, mul_assoc] using t
    have ⟨m, d⟩ := List.pairwise_cons.1 ((List.pairwise_middle (R := Disjoint on supp) fun h => Disjoint.symm h).1 d)
    convert ((h u d).sub t).congr' _ using 2; simp [signed]; ring
    filter_upwards [idem x, (eventually_all_finite (List.finite_toSet _)).2 fun y k => comm x y (m y k)] with i k m
    refine .symm <| (norm_mul_compl k (.list_prod_right _ _ ?_) (.list_prod_right _ _ ?_)).trans (by simp [mul_assoc])
    · exact List.forall_mem_map.2 fun y k => m y (List.mem_append_left _ k)
    exact List.forall_mem_map.2 fun y k => (Commute.one_right _).sub_right (commute_signed (m _ (List.mem_append_right _ (List.mem_map_of_mem k))))

theorem corank_le_norm {N : Lin} [Ranked N] {α : Type} (s : List α) (f : α → Op N) : 1 - rk (listSup s fun a => (f a).range) ≤ ‖(s.map (1 - f ·)).prod‖ := by
  have mem (v : Unit → N.M) : (v - fun _ => (s.map (1 - f ·)).prod (v ())) ∈ listSup s fun a => (f a).range := by
    induction s with
    | nil => simp
    | cons x s h => exact Lin.Sub.mem_sup.2 ⟨fun _ => _, Op.mem_range.2 ⟨(s.map (1 - f ·)).prod (v ()), rfl⟩, _, h, by ext; simp; abel⟩
  rw [sub_le_comm, ← Op.rk_ker]
  exact rk_mono fun v m => by simpa [Op.mem_ker.1 m, Pi.sub_def] using mem v

theorem Fld.exists_of_projections {p : ℕ} (F : Fld p) (supp : G → Finset Site) (supp_smul : ∀ (g : Laurent.Sym) x, supp (g • x) = (supp x).image g)
    (smul_eq : ∀ (g : Laurent.Sym) x, (∀ s ∈ supp x, g s = s) → g • x = x) (e : J → G → Op F.L) (r : G → ℝ) (r_smul : ∀ (g : Laurent.Sym) x, r (g • x) = r x)
    (idem : ∀ x, ∀ᶠ i in l, e i x * e i x = e i x) (comm : ∀ x y, Disjoint (supp x) (supp y) → ∀ᶠ i in l, Commute (e i x) (e i y))
    (indep : ∀ s : List G, s.Pairwise (Disjoint on supp) → Tendsto (fun i => ‖(s.map (e i)).prod‖) l (𝓝 (s.map r).prod)) :
    ∃ (F' : Fld p) (_ : Products F'.L) (A : G → Op F'.L), F ≤ F' ∧ (∀ (g : Laurent.Sym) x, A (g • x) = g • A x) ∧ (∀ x, ‖A x‖ = r x) ∧
      ∀ w : FreeRing G, (∀ g : Laurent.Sym, ∀ᶠ i in l, FreeRing.lift (fun x => e i (g • x)) w = 0) → FreeRing.lift A w = 0 := by
  obtain ⟨K, _, _, _, ⟨σ⟩⟩ := Laurent.exists_products (Maass.IsRich.out (k := F.L))
  obtain ⟨φ, n, c⟩ : ∃ φ : Op F.L →+* Op K, (∀ x, ‖φ x‖ = ‖x‖) ∧ ∀ a x, Commute (moveOp TestsBoundedBy.even a) (φ x) :=
    ⟨(moveOp TestsBoundedBy.odd).comp (Op.mapHom σ.toHom), by simp [moveOp, ← Op.rk_range], fun _ _ => (even_apart_odd ..).commute⟩
  replace idem (x) : ∀ᶠ i in l, φ (e i x) * φ (e i x) = φ (e i x) := (idem x).mono fun _ h => by rw [← map_mul, h]
  replace comm (x y) (d) := (comm x y d).mono fun _ h => h.map φ
  let Z : Registers (Op K) (G ⊕ G) l fun _ => K :=
    { supp x := supp (x.elim id id)
      supp_smul := by simp [supp_smul]
      smul_eq := by rintro g (x | x) h <;> simp [smul_eq g x h]
      ρ _ := moveOp TestsBoundedBy.even
      op i := signed fun x => φ (e i x)
      commute_ρ _ _ := .of_forall fun _ => commute_signed (c ..)
      commute d := (comm _ _ d).mono fun i h => commute_signed (commute_signed (e := fun x => φ (e i x)) h.symm).symm
      Test x t := signed r x = t
      test_smul g := by simp [signed, r_smul]
      exists_prev := by
        rintro x _ rfl
        refine ⟨x.swap, by cases x <;> simp [signed], by cases x <;> exact le_rfl, fun g => (idem (g • x.elim id id)).mono fun i h => ?_⟩
        cases x <;> simpa [signed, mul_sub, sub_mul, sub_eq_zero] using h.symm
      indep {s} t d ε p := by
        have := tendsto_signed (r := r) idem comm (fun s d => (indep s d).congr fun _ => by rw [← n, map_list_prod, List.map_map]; rfl) (s.map Prod.fst) []
          (by simpa [List.pairwise_map, onFun] using d)
        simp only [List.map_nil, List.prod_nil, one_mul, List.map_map] at this
        rw [List.map_congr_left (f := (1 - signed r ·) ∘ Prod.fst) (g := (1 - ·.2)) fun u m => congrArg (1 - ·) (t u m)] at this
        exact (this.eventually_le_const (lt_add_of_pos_right _ p)).mono fun i => (corank_le_norm ..).trans }
  obtain ⟨L, _, _, P, j, A, s, t, rel⟩ := Z.exists_lin
  have : Maass.IsRich L := ⟨P.out.rich⟩
  have τ := j.toSitedFieldEmbedding.comp σ
  have := HasChar.of_hom (p := p) τ.toHom
  refine ⟨.of L, P, fun x => A (.inl x), ⟨τ⟩, fun g x => s g (.inl x), fun x => t (.inl x) _ rfl, fun w h => ?_⟩
  have := rel (FreeRing.lift (fun x => .of (.inr (.inl x))) w) fun g => (h g).mono fun i h => by
    simpa [DeFinettiTheory.map_lift, Z, signed] using congrArg φ h
  simpa [DeFinettiTheory.map_lift] using this

open Maass in
theorem Fld.exists_ge {p : ℕ} {I : Type} [Nonempty I] {F : I → Fld p} (d : Directed (· ≤ ·) F) : ∃ F', ∀ i, F i ≤ F' := by
  classical
  let _ := Preorder.lift F
  have : IsDirectedOrder I := ⟨d⟩
  refine ⟨.uprod (.of atTop) F, fun i => ?_⟩
  have ev : ∀ᶠ j in Ultrafilter.of (atTop : Filter I), F i ≤ F j := Ultrafilter.of_le _ (eventually_ge_atTop i)
  let φ {ι : Type} [Finite ι] (X : (F i).L.Sub ι) (j : I) : (F j).L.Sub ι := if h : F i ≤ F j then h.some X else ⊥
  have (ι : Type) [Finite ι] (X : (F i).L.Sub ι) : HasLim (φ X) := .of_imp (fun _ => X) fun j S o => by unfold φ; split <;> simp [o]
  refine ⟨⟨.mk' (fun X => ulim (.of atTop) (φ X)) (fun X Y => ?_) (fun f X => ?_) fun f X => ?_,
    fun X => rk_ultralimit_eq (X := φ X) (tendsto_const_nhds.congr' (ev.mono fun _ h => by simp [φ, h]))⟩, fun g X => ?_⟩
  on_goal 4 => refine .trans ?_ (ultralimit_perm (φ X) g)
  on_goal 3 => rw [← ultralimit_comap]
  on_goal 2 => rw [← ultralimit_map₂]
  on_goal 1 => rw [← ultralimit_inf]
  all_goals exact ultralimit_congr₄ (X := φ _) (ev.mono fun _ h => by simp [φ, h])

end RamanujanBound

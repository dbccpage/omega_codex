import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Polytope.HodgeBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Norm.HodgePolarisation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Norm.ProfileIntegral
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Norm.RoundNorm

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit
open Grand.Limit Filter Fibres

section
variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {B A A' Q Q' : P → ℝ} {𝒯 : ∀ H : (convex P).Convex, Deg H → Set (Transport.Test H)} {K : ℝ}

theorem Model.HasTheta.model (Y : X.Over) : X.HasTheta B → Y.model.HasTheta B
  | ⟨C, θ, b, p, k, e⟩ => ⟨C, θ, b, p, fun i => ⟨(k i).1, (k i).2.1, (k i).2.2.1, (k i).2.2.2.pull Y.toModel⟩,
    fun _ _ _ p d l big => (e p d l ⟨big.1, big.2, big.3⟩).mono fun _ h => h.pull Y.toModel⟩

namespace Strong

variable (X B A Q 𝒯) in
structure Reaches : Prop where
  nef : IsConvex A
  pos : 0 ≤ A
  out : ∃ W : ℕ → P → ℝ, X.ExcessTendstoZero B atTop (fun _ => A) W ∧ ∀ k, IsConvex (W k) ∧ X.AtMost B 0 (W k) ∧ IsConvex (Q - W k) ∧ HasSmallNormOnCover X B (W k ⊔ 0) 𝒯

theorem Reaches.add : Reaches X B A Q 𝒯 → Reaches X B A' Q' 𝒯 → Reaches X B (A + A') (Q + Q') 𝒯
  | ⟨c, p, W, l, a⟩, ⟨c', p', W', l', b⟩ => ⟨c.add c', add_nonneg p p', W + W', l.add l', fun k => ⟨(a k).1.add (b k).1, add_zero (0 : P → ℝ) ▸ (a k).2.1.add (b k).2.1,
    ((a k).2.2.1.add (b k).2.2.1).congr fun _ => by dsimp; ring, ((a k).2.2.2.add (b k).2.2.2).mono fun _ => by dsimp; grind⟩⟩

variable (X) in
theorem exists_reaches [NeZero d] (one : 1 ≤ K) : ∃ C > 0, ∀ {B A Q 𝒯}, Reaches X B A (K • Q) 𝒯 → X.HasTheta B → 0 ≤ B → IsConvex B → ∀ᶠ H in polars P, X.IsBig H.1 → Grows (𝒯 H) →
    ∀ a ≥ 0, Full X (𝒯 H) A ∅ a → ∀ ⦃b : Deg H⦄, b.1 = B → HasNorm X (𝒯 H) Q ∅ b (C * a) := by
  refine (exists_hodge X one).imp fun C => .imp_right fun hodge B A Q 𝒯 ⟨c, pos, W, late, each⟩ theta B0 cB => ?_
  have div (k) : W k ⊔ 0 ∈ (convex P).Div := Tests.Space.sup_div (Tests.Space.mem_div (each k).1) (zero_mem _)
  filter_upwards [polars_mem (Tests.Space.mem_div (Y := convex P) c),
    eventually_countable_forall.2 fun k => (polars_mem (div k)).and ((each k).2.2.2.hasNorm theta B0 cB (div k) le_sup_right)] with H mem edge big grows a a0 full b eb
  subst eb
  refine hodge (Ω := ⟨A, mem⟩) big grows cB c pos late (fun k => ⟨(each k).1, (each k).2.1, (each k).2.2.1, (edge k).1, (edge k).2 big grows ?_ rfl⟩) a0 full
  exact ((Transport.IsAmple.polar (A := X.self.all.rich H)).eventually ⟨A, mem⟩).mono fun r dom => ⟨a, a0, fun _ _ _ _ _ _ h am has =>
    full am (sub_add_sub_cancel h.1 (r • H.1) A ▸ Divisors.add_mem has dom.2)⟩

end Strong

end

namespace Main.Choices
open Strong
variable {G : Given} (C : Choices G)

abbrev poles : C.Top → ℝ := C.T.poles ∘ C.place 0

theorem lifting_place (i) : Lifting C.total C.top (C.place i) := (C.lifting_total.andThen (C.lifting_side i)).andThen C.lifting_down

theorem poles_nonneg : 0 ≤ C.poles := fun _ => C.T.poles_nonneg _

theorem poles_eq (i) : C.T.poles ∘ C.place i = C.poles := funext fun _ => Total.poles_twin ..

theorem poles_add : C.T.poles = C.fast + C.slow := funext fun _ => (congrArg₂ (· + ·) (Infinity.Pole.legs_det _).1 (Infinity.Pole.legs_det _).2).symm

theorem convex_poles : IsConvex C.T.poles := (C.T.isShtukas C.atlases.one).convex_legs

theorem hasTheta_top : C.top.HasTheta C.poles := by
  refine .model _ ((((((C.atlases.above.hasTheta.line ?_).line ?_).line ?_).line ?_).line ?_).line ?_) <;> exact fun _ => C.T.poles_nonneg _

def onSides (Q : Fin 2 → C.T.P → ℝ) : Option (Fin 2) → C.Top → ℝ
  | some i => Q i ∘ C.place i
  | none => Q 0 ∘ C.place 0 + Q 1 ∘ C.place 1

variable [C.HasGrids] (a : Fin 2 → signs)

abbrev densities (k : Option (Fin 2)) (j : ℕ) (y : ℝ) :=
  values ((FilterPositions.towerLevels C (k.getD 0)).X j).base (C.factorParameters a k).lines (C.slow ∘ C.place (k.getD 0)) (C.density a k j) y (n := G.n)

abbrev factorsOf (k : Option (Fin 2)) := (k.elim [0, 1] ([·])).map fun i => (C.place i, (a i).1)

omit [C.HasGrids] in
theorem areFactors (k : Option (Fin 2)) (j) : AreFactors (n := G.n) C.N ((FilterPositions.towerLevels C (k.getD 0)).X j).base C.pr C.S (C.factorsOf a k) :=
  have rank : 2 ≤ Grand.frank G.n := Nat.le_of_succ_le G.rank
  List.forall_mem_map.2 fun i _ => ⟨(C.lifting_place i).pulls,
    Summit.Cover.Bands.isFactor _ ((C.lifting_place i).family C.family) (fun q => congrArg (·.1) ((C.twin (C.down q)).base i _)) rank (C.classes.good · · |>.1),
    (Finset.forall_mem_insert _ _ (‖·‖ ≤ (1 : ℝ))).2 (by simp) _ (a i).2⟩

set_option maxHeartbeats 600000 in
theorem fades_densities (k : Option (Fin 2)) (j y) {i} (e : k.getD i = i) {u : C.T.P → ℝ} (c : IsConvex u) : HasSmallNormOnCover C.top C.poles (u ∘ C.place i) (C.densities a k j y) := by
  obtain ⟨⟨f⟩, _, _, suits⟩ := And.intro (C.lifting_place i).hom (C.isSolved a k).suits
  have rank : 2 ≤ Grand.frank G.n := Nat.le_of_succ_le G.rank
  have deg := ((FilterPositions.towerLevels C (k.getD 0)).X j).hasDegrees suits.family.dets
  have rule := C.isRule a k j
  have := ((FilterPositions.towerLevels C (k.getD 0)).X j).countable.2
  rw [show (C.factorParameters a k).forms = (C.factorsOf a k).map (.map (C.pr ∘ ·) id) by cases k <;> rfl] at rule
  obtain ⟨J⟩ := ((FilterPositions.towerLevels C (k.getD 0)).legs j).to_subtype
  have good := ((FilterPositions.towerLevels C (k.getD 0)).X j).good _ J.2
  have factors := C.areFactors a k j
  rw [← C.poles_eq i]
  have self {P : Type} [Divisors P] {d} {X : Summit.Model P d} {Z} (p : 0 ≤ Z) : X.Negligible Z Z := .of_le (c := 1) p (.of_convex (by simpa using! IsConvex.zero))
  exact fades (J := J) C.family rank suits.tame deg rule (FormsAsCovers.Cover.Eqns.isChebotarev_onto C.frob.isChebotarev (C.tower.towerLevels.C j).onto)
    (FormsAsCovers.Close.lie_flow _ (C.tower.towerLevels.C j).lie) good factors (List.mem_map_of_mem (a := i) (by cases k; fin_cases i <;> simp; simpa using e.symm))
    ((Total.isSolid C.atlases.one (B := ⟨_, C.convex_poles⟩) c C.T.poles_nonneg (self C.T.poles_nonneg)).pull
      (C := ⟨_, f.isPull.convex C.convex_poles⟩) f C.T.poles_nonneg (fun _ => C.T.poles_nonneg _) (self fun _ => C.T.poles_nonneg _))

theorem eventually_full (k : Option (Fin 2)) (j y) : ∀ᶠ H in polars C.Top, ∀ᶠ r : ℝ in atTop, ∃ c ≥ 0, Full C.top (C.densities a k j y H) (r • H.1) ∅ c := by
  obtain ⟨_, _, suits⟩ := (C.isSolved a k).suits
  obtain ⟨U, cU, round⟩ := exists_round (N := C.N) C.top C.family (Nat.le_of_succ_le G.rank) suits.tame
  obtain ⟨c, c0, round⟩ := round (C.factorParameters a k).lines (C.factorsOf a k) y 1 le_rfl
  have deg := ((FilterPositions.towerLevels C (k.getD 0)).X j).hasDegrees suits.family.dets
  have rule := C.isRule a k j
  have := ((FilterPositions.towerLevels C (k.getD 0)).X j).countable.2
  rw [show (C.factorParameters a k).forms = (C.factorsOf a k).map (.map (C.pr ∘ ·) id) by cases k <;> rfl] at rule
  obtain ⟨J⟩ := ((FilterPositions.towerLevels C (k.getD 0)).legs j).to_subtype
  have good := ((FilterPositions.towerLevels C (k.getD 0)).X j).good _ J.2
  filter_upwards [round (J := J) deg rule good (C.areFactors a k j), eventually_all.2 fun i => polars_mem (Tests.Space.mem_div (Y := convex C.Top) ((C.lifting_place i).pulls cU))] with H full mem
  exact (eventually_all.2 fun i => (Transport.IsAmple.polar (A := C.top.self.all.rich H)).eventually ⟨_, mem i⟩).mono fun r dom => ⟨c, c0, full _ (List.forall_mem_map.2 fun i _ => by rw [one_smul]; exact (dom i).2)⟩

theorem eventually_vanishes (k : Option (Fin 2)) (y) {i} (e : k.getD i = i) {z : C.T.P → ℝ} (c : IsConvex z) (pos : 0 ≤ z) :
    ∀ᶠ H in polars C.Top, C.top.IsBig H.1 → ∀ j ⦃b : Deg H⦄, b.1 = C.poles → HasNorm C.top (C.densities a k j y H) 0 {z ∘ C.place i} b 0 :=
  (eventually_countable_forall.2 fun j => ((C.fades_densities a k j y e c).hasNorm C.hasTheta_top C.poles_nonneg ((C.lifting_place 0).pulls C.convex_poles)
    (Tests.Space.mem_div ((C.lifting_place i).pulls c)) (pos <| C.place i ·)).and (C.eventually_full a k j y)).mono fun H h big j => (h j).1 big (grows_values H) (h j).2

set_option maxHeartbeats 1000000 in
theorem exists_strong (k : Option (Fin 2)) (y : ℝ) {K : ℝ} (one : 1 ≤ K) : ∃ c ≥ 0, ∀ Q : Fin 2 → C.T.P → ℝ,
    (∀ i, k.getD i = i → ∃ U, Polytope.Exceeds C.total (C.fast + ∑ j, ![C.slow] j) majorant U (K • Q i)) →
    ∀ᶠ H in polars C.Top, C.top.IsBig H.1 → ∀ j ⦃b : Deg H⦄, b.1 = C.poles → HasNorm C.top (C.densities a k j y H) (C.onSides Q k) ∅ b c := by
  let l := C.factorsOf a k
  obtain ⟨_, _, suits⟩ := (C.isSolved a k).suits
  have rank : 2 ≤ Grand.frank G.n := Nat.le_of_succ_le G.rank
  obtain ⟨U, cU, round⟩ := exists_round (N := C.N) C.top C.family rank suits.tame
  obtain ⟨M, le⟩ := Divisors.exists_le cU
  obtain ⟨M, M1, le⟩ : ∃ M ≥ (1 : ℝ), ∀ p, |U p| ≤ M * majorant p := ⟨max 1 M, le_max_left .., fun p => (le p).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (majorant_pos p).le)⟩
  obtain ⟨A, cA, A0, A1, dom⟩ : ∃ A : C.T.P → ℝ, IsConvex A ∧ 0 ≤ A ∧ A ≤ majorant ∧ IsConvex ((2 * M) • A - U) := by
    have M0 : 0 < M := by positivity
    have c := Divisors.smul_mem M0.le (Divisors.majorant_mem (P := C.T.P))
    exact ⟨(2 * M)⁻¹ • (U + M • majorant), Divisors.smul_mem (by positivity) (Divisors.add_mem cU c),
      fun p => mul_nonneg (by positivity) (show 0 ≤ U p + M * _ by linarith only [abs_le.1 (le p)]),
      fun p => (inv_mul_le_iff₀ (by positivity)).2 (show U p + M * _ ≤ _ by linarith only [abs_le.1 (le p)]), by rwa [smul_inv_smul₀ (by positivity), add_sub_cancel_left]⟩
  obtain ⟨⟨c, c0, round⟩, D, D0, hodge⟩ := And.intro (round (C.factorParameters a k).lines l y (2 * M) (by linarith)) (exists_reaches C.top one)
  refine ⟨D * c, by positivity, fun Q exceeds => (eventually_countable_forall.2 fun j => ?_).mono fun _ (h : ∀ _, _ → _) big j => h j big⟩
  have deg := ((FilterPositions.towerLevels C (k.getD 0)).X j).hasDegrees suits.family.dets
  have rule := C.isRule a k j
  have := ((FilterPositions.towerLevels C (k.getD 0)).X j).countable.2
  rw [show (C.factorParameters a k).forms = l.map (.map (C.pr ∘ ·) id) by cases k <;> rfl] at rule
  obtain ⟨J⟩ := ((FilterPositions.towerLevels C (k.getD 0)).legs j).to_subtype
  have good := ((FilterPositions.towerLevels C (k.getD 0)).X j).good _ J.2
  have factors := C.areFactors a k j
  have reach (i) (e : k.getD i = i) : Reaches C.top C.poles (A ∘ C.place i) (K • Q i ∘ C.place i) (C.densities a k j y) := by
    obtain ⟨⟨f⟩, _, W, V, late, within⟩ := And.intro (C.lifting_place i).hom (exceeds i e)
    rw [show C.fast + ∑ j, ![C.slow] j = C.T.poles by rw [Fin.sum_univ_one]; exact C.poles_add.symm] at late within
    rw [← C.poles_eq i]
    refine ⟨f.isPull.convex cA, (A0 <| C.place i ·), (W · ∘ C.place i), (((Model.AtMost.of_le C.T.poles_nonneg A1).late _).trans late).pull f, fun m =>
      ⟨f.isPull.convex (within m).convex.1, ((Model.AtMost.of_le C.T.poles_nonneg (le_sup_right.trans (within m).le)).trans (within m).poles).pull f,
        f.isPull.convex (within m).inside, ?_⟩⟩
    exact (C.poles_eq i).symm ▸ C.fades_densities a k j y e (Divisors.sup_mem (within m).convex.1 IsConvex.zero)
  have both : Reaches C.top C.poles (C.onSides (fun _ => A) k) (K • C.onSides Q k) (C.densities a k j y) := by
    cases k
    exacts [by rw [onSides, onSides, smul_add]; exact (reach 0 rfl).add (reach 1 rfl), reach _ rfl]
  filter_upwards [hodge both C.hasTheta_top C.poles_nonneg ((C.lifting_place 0).pulls C.convex_poles), round (J := J) deg rule good factors] with H hodge round big
  refine hodge big (grows_values H) c c0 (round _ (List.forall_mem_map.2 ?_))
  have x (i) := (C.lifting_place i).pulls dom
  have z (i) := (C.lifting_place i).pulls (Divisors.smul_mem (c := 2 * M) (by positivity) cA)
  obtain _ | i := k
  · exact List.forall_mem_cons.2 ⟨((x 0).add (z 1)).congr fun _ => by dsimp [onSides]; ring,
      List.forall_mem_singleton.2 (((x 1).add (z 0)).congr fun _ => by dsimp [onSides]; ring)⟩
  exact List.forall_mem_singleton.2 (x i)

end Main.Choices

end FormsAsCovers.Summit

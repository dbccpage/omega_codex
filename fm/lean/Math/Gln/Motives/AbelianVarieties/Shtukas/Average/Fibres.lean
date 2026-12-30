import Gln.Motives.AbelianVarieties.Shtukas.Average.Tame
import Gln.Motives.AbelianVarieties.Shtukas.Average.Height
import Gln.Motives.AbelianVarieties.Shtukas.State.Basic
import Gln.Motives.AbelianVarieties.Shtukas.Basic.Adic
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter Topology Set
open scoped ENNReal
namespace Average

section
variable {I : Index} {S : I → System} {φ ψ : Fibre I S} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
  {y z : ∀ i, (S i).Flag (Ω i)}

theorem tame_whole (h : I.Sample Ω) (b : ℝ) : I.Tame fun i => (S i).whole (Ω i) b := by
  obtain ⟨a, -, k⟩ := h.exists_log_le
  refine tame_chart (B := b ^ 2 * a) (.of_forall fun _ => ⟨fun _ _ h => Quotient.exact (congrFun h ()),
    fun f => ⟨(f ()).out, funext fun _ => Quotient.out_eq _⟩⟩) (k.mono fun i k => ((S i).size_whole_sq b).le.trans ?_)
  rw [mul_assoc]; gcongr

theorem tame_quot {X : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)] (h : I.Sample X) (D : ∀ i, AddSubgroup (X i)) :
    I.Tame fun i => (S i).quot (D i) := by
  obtain ⟨a, -, k⟩ := h.exists_log_le
  choose ι _ q h _ m using fun i => (S i).exists_chart_quot (A := {D i}) (B := {D i})
    subsingleton_singleton.isChain subsingleton_singleton.isChain
  choose c e using fun i => m i (D i) (by simp)
  simp only [← e]
  refine tame_chart (B := a) (.of_forall h) (k.mono fun i k => le_trans ?_ k)
  rw [e, System.size_quot_sq]
  exact Real.log_le_log (Nat.cast_pos.2 (Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite))
    (Nat.cast_le.2 (Nat.le_of_dvd Nat.card_pos (D i).index_dvd_card))

theorem gt_of_pairing (φ : Fibre I S) (h : I.Tame y) (k : I.Tame z) {a : ℝ} (l : a < φ.pairing y z) :
    ∀ᶠ c in 𝓝[>] 0, ∀ᶠ i in I.𝒰, a < GaussianFoundations.Flag.pair ((φ.red c i).flag (y i)) ((φ.red c i).flag (z i)) / I.U i :=
  (φ.tendsto_curry h.normed k.normed).eventually_const_lt l

theorem lt_of_pairing (φ : Fibre I S) (h : I.Tame y) (k : I.Tame z) {a : ℝ} (l : φ.pairing y z < a) :
    ∀ᶠ c in 𝓝[>] 0, ∀ᶠ i in I.𝒰, GaussianFoundations.Flag.pair ((φ.red c i).flag (y i)) ((φ.red c i).flag (z i)) / I.U i < a :=
  (φ.tendsto_curry h.normed k.normed).eventually_lt_const l

theorem pairing_whole_le (φ : Fibre I S) (h : I.Tame y) (s : I.Sample Ω) :
    φ.pairing y (fun i => (S i).whole (Ω i) 1) + φ.pairing y (fun i => (S i).whole (Ω i) (-1)) ≤ 0 := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨c, a, b⟩ := ((gt_of_pairing φ h (tame_whole s 1) (sub_lt_self _ (half_pos hε))).and
    (gt_of_pairing φ h (tame_whole s (-1)) (sub_lt_self _ (half_pos hε)))).exists
  obtain ⟨i, a, b⟩ := (a.and b).exists
  have := GaussianFoundations.Flag.le_pair_add_left ((φ.R c i).whole (Ω i) 1) ((φ.R c i).whole (Ω i) (-1)) ((φ.red c i).flag (y i))
  rw [System.whole_add_whole₂, add_neg_cancel, System.whole_zero, GaussianFoundations.Flag.pair_zero_left] at this
  rw [System.Hom.flag_whole, GaussianFoundations.Flag.pair_comm] at a b
  have := div_nonpos_of_nonpos_of_nonneg this (I.U_nonneg i)
  rw [add_div] at this
  linarith

end

section
variable {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} {y z : ∀ i, W.Flag (Ω i)}

theorem id_flag {S : System} (h : S.Exact) {Ω : Type} (y : S.Flag Ω) : (System.Hom.id h).flag y = y := FiniteCoverTheory.Flags.push_id y

theorem same_generic : (W.generic I).Same y z ↔ ∀ ε > 0, ∀ᶠ i in I.𝒰, dist (y i) (z i) ≤ ε * √(I.U i) := by
  have e (c i) : dist (((W.generic I).red c i).flag (y i)) (((W.generic I).red c i).flag (z i)) = dist (y i) (z i) :=
    congrArg₂ (dist (α := W.Flag (Ω i))) (id_flag W.exact (y i)) (id_flag W.exact (z i))
  simp only [Fibre.Same, e, eventually_const]

theorem tendsto_generic [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] (h : I.Tame y) (k : I.Tame z) :
    Tendsto (fun i => GaussianFoundations.Flag.pair (y i) (z i) / I.U i) I.𝒰 (𝓝 ((W.generic I).pairing y z)) := by
  rw [HeightedPlaceSystem.generic, Fibre.pairing_of_self]
  exact ((Index.Tame.normed (S := fun _ => W.toSystem) h).bounded_pair (Index.Tame.normed (S := fun _ => W.toSystem) k)).tendsto

theorem meet_le (W : HeightedPlaceSystem) {Ω : Type} [Finite Ω] [Nonempty Ω] (ω : W.Place) (X Y : W.L Ω) {Δ Δ' : ℝ} (h : Δ' ≤ max Δ 0) :
    W.meet ω Δ X Y ≤ W.meet ω Δ' X Y := by
  rcases le_total Δ 0 with l | l
  · exact (tendsto_nhds_unique (W.tendsto_meet ω X Y l) (W.tendsto_meet ω X Y (by simpa [l] using h))).le
  · exact W.antitone_meet ω X Y (by simpa [l] using h)

end

theorem generic_finer (W : HeightedPlaceSystem) {I : Index} (φ : W.Fibre I) :
    (W.generic I).Finer φ := fun _ _ => .of_forall fun c => .of_forall fun i Ω _ _ X Y =>
  ((φ.red c i).len_sub (X ⊓ Y)).ge.trans (FiniteCoverTheory.Flags.rk_monotone (GaussianFoundations.Flag.Map.inf_le (φ.red c i).subFlagMap₂ X Y))

theorem fibre_finer (W : HeightedPlaceSystem) {I : Index} (ω : I → W.Place) {Δ Δ' : I → ℝ} (C : ℝ) :
    0 ≤ C → (∀ᶠ i in I.𝒰, Δ' i ≤ C * Δ i) →
    (W.fibre I ω Δ).Finer (W.fibre I ω Δ') := fun hC h c hc => by
  filter_upwards [Ioo_mem_nhdsGT (show 0 < c / (C + 1) by positivity)] with c' ⟨p, l⟩
  rw [lt_div_iff₀ (by positivity)] at l
  filter_upwards [h] with i h Ω _ _ X Y
  refine meet_le W _ X Y ((mul_le_mul_of_nonneg_left h p.le).trans ?_)
  rcases le_total (Δ i) 0 with n | n
  · exact le_max_of_le_right (mul_nonpos_of_nonneg_of_nonpos p.le (mul_nonpos_of_nonneg_of_nonpos hC n))
  · exact le_max_of_le_left (by nlinarith)

private theorem dist_flag_le {S T T' : System} (f : S.Hom T) (g : S.Hom T') {Ω : Type} [Finite Ω] [Nonempty Ω] {y z : S.Flag Ω}
    (le : ∀ s t, GaussianFoundations.rk (f.sub (y s) ⊓ f.sub (z t)) ≤ GaussianFoundations.rk (g.sub (y s) ⊓ g.sub (z t))) :
    dist (g.flag y) (g.flag z) ≤ dist (f.flag y) (f.flag z) := by
  simp only [System.Hom.flag_eq_map]
  exact dist_le_dist (f.grade _) (g.grade _) le

private theorem pair_flag_le {S T T' : System} (f : S.Hom T) (g : S.Hom T') {Ω : Type} [Finite Ω] [Nonempty Ω] {y z : S.Flag Ω}
    (le : ∀ s t, GaussianFoundations.rk (f.sub (y s) ⊓ f.sub (z t)) ≤ GaussianFoundations.rk (g.sub (y s) ⊓ g.sub (z t))) :
    GaussianFoundations.Flag.pair (f.flag y) (f.flag z) ≤ GaussianFoundations.Flag.pair (g.flag y) (g.flag z) := by
  simp only [System.Hom.flag_eq_map]
  exact pair_le_pair (f.grade _) (g.grade _) le

theorem finer_same {I : Index} {S : I → System} {φ ψ : Fibre I S} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y z : ∀ i, (S i).Flag (Ω i)} :
    φ.Finer ψ → φ.Same y z → ψ.Same y z := fun f h ε hε => by
  obtain ⟨c, h, hc⟩ := ((h ε hε).and self_mem_nhdsWithin).exists
  filter_upwards [f c hc] with c' f
  filter_upwards [f, h] with i f h
  exact (dist_flag_le (φ.red c i) (ψ.red c' i) fun _ _ => f _ _ _).trans h

theorem finer_pairing_le {I : Index} {S : I → System} {φ ψ : Fibre I S} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y z : ∀ i, (S i).Flag (Ω i)} :
    φ.Finer ψ → I.Tame y → I.Tame z → φ.pairing y z ≤ ψ.pairing y z := fun f h k => not_lt.1 fun l => by
  obtain ⟨a, l, r⟩ := exists_between l
  obtain ⟨c, r, hc⟩ := ((gt_of_pairing φ h k r).and self_mem_nhdsWithin).exists
  obtain ⟨c', l, f⟩ := ((lt_of_pairing ψ h k l).and (f c hc)).exists
  obtain ⟨i, l, r, f⟩ := (l.and (r.and f)).exists
  exact (l.trans r).not_ge (div_le_div_of_nonneg_right
    (pair_flag_le (φ.red c i) (ψ.red c' i) fun _ _ => f _ _ _) (I.U_nonneg i))

theorem finer_mor {I : Index} {S : I → System} {φ ψ : Fibre I S} {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)] [∀ i, AddCommGroup (X' i)] [∀ i, Finite (X' i)]
    {Y : ∀ i, (S i).Flag (X i)} {Y' : ∀ i, (S i).Flag (X' i)} {f : ∀ i, X i →+ X' i} :
    φ.Finer ψ → φ.Mor Y Y' f → ψ.Mor Y Y' f := finer_same

theorem finer_bdd {I : Index} {S : I → System} {φ ψ : Fibre I S} {R M : Type} [CommRing R] [Adic R] [AddCommGroup M] [Module R M] {M' : Type} [AddCommGroup M'] [Module R M']
    [Module.Finite R M] [Module.Finite R M'] {Y : ∀ i, (S i).Boxes R M} {Y' : ∀ i, (S i).Boxes R M'} {f : I → M →ₗ[R] M'} {a : ℝ} :
    φ.Finer ψ → φ.Bdd Y Y' f a → ψ.Bdd Y Y' f a := fun k h n t t' a b c d => finer_mor k (h n t t' a b c d)

theorem finer_state {I : Index} {S : I → System} {φ ψ : Fibre I S} {X : I → Type} [∀ i, AddCommGroup (X i)] {Y : ∀ i, (S i).Flag (X i)} :
    φ.Finer ψ → φ.State Y → ψ.State Y := fun f h =>
  have := h.finite
  ⟨h.finite, h.sample, h.tame, h.mean, finer_mor f h.self, finer_mor f h.zero, h.whole.imp fun _ a => ⟨a.1, finer_mor f a.2⟩,
    (pairing_whole_le ψ h.tame h.sample).antisymm (h.cancel.ge.trans
      (add_le_add (finer_pairing_le f h.tame (tame_whole h.sample _)) (finer_pairing_le f h.tame (tame_whole h.sample _))))⟩

theorem finer_rk_le {I : Index} {S : I → System} {φ ψ : Fibre I S} {X : I → Type} [∀ i, AddCommGroup (X i)] {Y : ∀ i, (S i).Flag (X i)}
    {X' : I → Type} [∀ i, AddCommGroup (X' i)] :
    φ.Finer ψ → φ.State Y → ∀ f : ∀ i, X i →+ X' i, ψ.rk Y f ≤ φ.rk Y f := fun f h _ =>
  have := h.finite
  neg_le_neg (finer_pairing_le f h.tame (tame_quot h.sample _))

theorem rk_id {I : Index} {S : I → System} (φ : Fibre I S) {X : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]
    (Y : ∀ i, (S i).Flag (X i)) : φ.rk Y (fun _ => .id _) = -φ.pairing Y fun i => (S i).whole (X i) 1 := by
  simp only [Fibre.rk, AddMonoidHom.ker_id, System.quot_bot]

theorem finer_rk_id {I : Index} {S : I → System} {φ ψ : Fibre I S} {X : I → Type} [∀ i, AddCommGroup (X i)] {Y : ∀ i, (S i).Flag (X i)} :
    φ.Finer ψ → φ.State Y → ψ.rk Y (fun _ => .id _) = φ.rk Y fun _ => .id _ := fun f h => by
  have := h.finite
  refine (finer_rk_le f h _).antisymm ?_
  rw [rk_id, rk_id]
  linarith [h.cancel, (finer_state f h).cancel, finer_pairing_le f h.tame (tame_whole h.sample (-1))]

theorem box_of_le {I : Index} {S : I → System} {φ ψ : Fibre I S} {X : I → Type} [∀ i, AddCommGroup (X i)]
    {Y : ∀ i, (S i).Flag (X i)} {D : ∀ i, AddSubgroup (X i)} (h : φ.State Y) (b : ψ.Box Y D)
    (le : φ.pairing Y (fun i => (S i).quot (D i)) ≤ ψ.pairing Y fun i => (S i).quot (D i)) : φ.Box Y D := by
  have := h.finite
  have n := h.tame.normed
  have m := (tame_quot (S := S) h.sample D).normed
  have o := b.opp
  have l := φ.lim_le_pairing n m
  have := ge_of_tendsto' (b := 0) (((n.bounded_pair n).tendsto.add ((n.bounded_pair m).tendsto.const_mul 2)).add (m.bounded_pair m).tendsto)
    fun i => by
      rw [← mul_div_assoc, ← add_div, ← add_div, GaussianFoundations.Flag.pair_self, GaussianFoundations.Flag.pair_self, add_right_comm, ← size_sq_coneAdd]
      exact div_nonneg (sq_nonneg _) (I.U_nonneg i)
  refine ⟨h, ?_⟩
  simp only [Fibre.pairing_self, GaussianFoundations.Flag.pair_self] at o this ⊢
  linarith

theorem finer_box {I : Index} {S : I → System} {φ ψ : Fibre I S} {X : I → Type} [∀ i, AddCommGroup (X i)] {Y : ∀ i, (S i).Flag (X i)}
    {D : ∀ i, AddSubgroup (X i)} :
    φ.Finer ψ → φ.State Y → ψ.Box Y D → φ.Box Y D := fun f h b =>
  have := h.finite
  box_of_le h b (finer_pairing_le f h.tame (tame_quot h.sample _))

theorem finer_isLattice_of_rk {I : Index} {S : I → System} {φ ψ : Fibre I S} {R M : Type} [CommRing R] [Adic R] [AddCommGroup M] [Module R M]
    {Y : ∀ i, (S i).Boxes R M} :
    φ.Finer ψ → φ.IsLattice Y → (∀ n t : I → ℕ, I.Modulus n → t ≤ n →
      φ.rk (fun i => Y i (n i) (t i)) (fun i => Res.down R M (n i) (t i)) ≤
      ψ.rk (fun i => Y i (n i) (t i)) fun i => Res.down R M (n i) (t i)) → ψ.IsLattice Y := fun f h k =>
  have _ (n) : Finite (Res R M n) := (h.box (fun _ => n) (fun _ => n) (.const n) le_rfl).finite (Classical.arbitrary I)
  ⟨fun n t a b => box_of_le (finer_state f (h.box n t a b).toState) (h.box n t a b) (neg_le_neg_iff.1 (k n t a b)),
    fun m x s n t t' a b c d => finer_mor f (h.smul m x s n t t' a b c d), fun n n' t a b c => finer_mor f (h.down n n' t a b c)⟩

theorem finer_isLattice {I : Index} {S : I → System} {φ ψ : Fibre I S} {χ : Fibre I S} {R M : Type} [CommRing R] [Adic R] [AddCommGroup M] [Module R M]
    {Y : ∀ i, (S i).Boxes R M} :
    φ.Finer ψ → ψ.Finer χ → φ.IsLattice Y → χ.IsLattice Y → ψ.IsLattice Y := fun f g h k =>
  have _ (n) : Finite (Res R M n) := (h.box (fun _ => n) (fun _ => n) (.const n) le_rfl).finite (Classical.arbitrary I)
  ⟨fun n t a b => finer_box g (finer_state f (h.box n t a b).toState) (k.box n t a b),
    fun m x s n t t' a b c d => finer_mor f (h.smul m x s n t t' a b c d), fun n n' t a b c => finer_mor f (h.down n n' t a b c)⟩

theorem sameAt_same {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y z : ∀ i, W.Flag (Ω i)} {ω : I → W.Place} {Δ : I → ℝ} :
    W.SameAt ω Δ y z → (W.fibre I ω Δ).Same y z := fun h ε hε => by
  filter_upwards [Ioo_mem_nhdsGT one_pos] with c ⟨p, l⟩
  filter_upwards [h ε hε] with i h
  refine (dist_flag_le (W.red (ω i) (Δ i)) (W.red (ω i) (c * Δ i)) fun _ _ => meet_le W _ _ _ ?_).trans h
  rcases le_total (Δ i) 0 with n | n
  exacts [le_max_of_le_right (by nlinarith), le_max_of_le_left (by nlinarith)]

theorem sameAt_of_same {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y z : ∀ i, W.Flag (Ω i)} {ω : I → W.Place} {Δ Δ' : I → ℝ} :
    (W.fibre I ω Δ).Same y z →
    (∀ c > 0, ∀ᶠ i in I.𝒰, Δ' i ≤ c * Δ i) → W.SameAt ω Δ' y z := fun h k ε hε => by
  obtain ⟨c, h, hc⟩ := ((h ε hε).and self_mem_nhdsWithin).exists
  filter_upwards [h, k c hc] with i h k
  exact (dist_flag_le (W.red (ω i) (c * Δ i)) (W.red (ω i) (Δ' i)) fun _ _ =>
    meet_le W _ _ _ (le_max_of_le_left k)).trans h

theorem dist_zero_fibre {W : HeightedPlaceSystem} {I : Index} {Ω : Type} (ω : I → W.Place) (c : ℝ) (i : I) (y z : W.Flag Ω) :
    dist (((W.fibre I ω 0).red c i).flag y) (((W.fibre I ω 0).red c i).flag z) =
      dist (((W.atZero ω).red c i).flag ((W.red (ω i) 0).flag y)) (((W.atZero ω).red c i).flag ((W.red (ω i) 0).flag z)) := by
  simp only [HeightedPlaceSystem.atZero, Fibre.self, id_flag]
  exact congrArg (fun Δ => dist ((W.red (ω i) Δ).flag y) ((W.red (ω i) Δ).flag z)) (mul_zero c)

theorem same_zero {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y z : ∀ i, W.Flag (Ω i)} {ω : I → W.Place} :
    (W.fibre I ω 0).Same y z ↔ (W.atZero ω).Same (fun i => (W.red (ω i) 0).flag (y i)) (fun i => (W.red (ω i) 0).flag (z i)) := by simp only [Fibre.Same, dist_zero_fibre]

theorem pairing_zero {W : HeightedPlaceSystem} {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {y z : ∀ i, W.Flag (Ω i)} {ω : I → W.Place} :
    (W.fibre I ω 0).pairing y z = (W.atZero ω).pairing (fun i => (W.red (ω i) 0).flag (y i)) (fun i => (W.red (ω i) 0).flag (z i)) := by
  simp only [Fibre.pairing, pair_eq, dist_zero_fibre, System.Hom.size_flag]

theorem mor_zero {W : HeightedPlaceSystem} {I : Index} {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)] [∀ i, AddCommGroup (X' i)] [∀ i, Finite (X' i)]
    {Y : ∀ i, W.Flag (X i)} {Y' : ∀ i, W.Flag (X' i)} {f : ∀ i, X i →+ X' i} {ω : I → W.Place} :
    (W.fibre I ω 0).Mor Y Y' f ↔ (W.atZero ω).Mor (fun i => (W.red (ω i) 0).flag (Y i)) (fun i => (W.red (ω i) 0).flag (Y' i)) f := by
  simp only [Fibre.Mor, same_zero, System.Hom.flag_move, System.Hom.flag_oplus _ _ _ W.exact]

theorem state_zero {W : HeightedPlaceSystem} {I : Index} {X : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]
    {Y : ∀ i, W.Flag (X i)} {ω : I → W.Place} :
    (W.fibre I ω 0).State Y → (W.atZero ω).State (fun i => (W.red (ω i) 0).flag (Y i)) := fun h =>
  ⟨h.finite, h.sample, by simpa only [System.Hom.flag_eq_map] using tame_push h.tame fun i => (W.red (ω i) 0).grade _,
    by simpa using h.mean, mor_zero.1 h.self,
    by simpa using mor_zero.1 h.zero, h.whole.imp fun _ a => ⟨a.1, by simpa using mor_zero.1 a.2⟩,
    by simpa [pairing_zero] using h.cancel⟩

theorem rk_zero {W : HeightedPlaceSystem} {I : Index} {X : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]
    {X' : I → Type} [∀ i, AddCommGroup (X' i)] {Y : ∀ i, W.Flag (X i)} {f : ∀ i, X i →+ X' i} {ω : I → W.Place} :
    (W.fibre I ω 0).rk Y f = (W.atZero ω).rk (fun i => (W.red (ω i) 0).flag (Y i)) f := by simp only [Fibre.rk, pairing_zero, System.Hom.flag_quot]

end Average
end ShtukaTheory

import Gln.GaussianModel.SteinbergForms.AbsoluteConstants.FlatFields.Weight
import Gln.GaussianModel.MaassForms.RichFields.SupermodularMaximisers

noncomputable section
namespace SteinbergForms.Absolute.Flat
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ : Type} [Finite ι] [Finite κ] {k : SubField K} {q : Ratio} {X Y : K.Sub ι} {Z : K.Mod ι} {p p' : ℝ}

class IsConst (k : SubField K) : Prop where
  rich : k.Rich
  lat_map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X : K.Sub ι} : k X → lat (X.map f) = (lat X).map f

def score (q : Ratio) (Z : K.Mod ι) (p : ℝ) (X : K.Sub ι) : ℝ := rk X - p * wt q (lat X) Z

@[irreducible] def best (k : SubField K) (q : Ratio) (Z : K.Mod ι) (p : ℝ) : K.Sub ι := greatestMax (k ·) (score q Z p)

theorem wt_triangle (q : Ratio) (X Y Z : K.Mod ι) (v : X ≲ ball 0 := by within) (w : Y ≲ ball 0 := by within) :
    wt q X Z ≤ wt q X (Y ⊔ Z) + wt q Y Z := (wt_mono le_sup_left le_rfl (v.sup w)).trans_eq (wt_sup q X Y Z)


theorem exc_map_eq_exc_comap₂ {K : Lin} [Ranked K] (f : Mat ι κ) (X : K.Sub ι) (Y : K.Sub κ) : exc (X.map f) Y = exc X (Y.comap f) := by
  have := rk_exact f (X ⊓ Y.comap f)
  rw [map_inf_comap, inf_assoc, inf_eq_right.2 (Lin.Sub.comap_mono f bot_le)] at this
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; linarith [rk_exact f X]

variable [IsConst k]

theorem lat_sup_const (x : k X) (y : k Y) : lat (X ⊔ Y) = lat X ⊔ lat Y := by
  rw [Lin.Sub.sup_eq_map, IsConst.lat_map _ (k.prod x y), lat_prod, ← Lin.Sub.sup_eq_map]

theorem score_sup_eq_add_excess_sub (q Z p) (x : k X) (y : k Y) : score q Z p (X ⊔ Y) = score q Z p Y + exc X Y - p * wt q (lat X) (lat Y ⊔ Z) := by
  rw [score, score, lat_sup_const x y, wt_sup q (lat X) (lat Y) Z, exc]; ring

theorem supermodular_penalizedRank (q) (Z : K.Mod ι) (h : 0 ≤ p) : Supermodular (k ·) (score q Z p) where
  nonempty := ⟨_, k.top⟩
  sup := k.sup
  inf := k.inf
  add_le {X Y} x y := by
    have e := score_sup_eq_add_excess_sub q Z p x (k.inf x y)
    rw [sup_inf_self, excess_of_ge₂ inf_le_left, ← excess_eq_rank_sub_rank_inf₂] at e
    have : wt q (lat X) (lat Y ⊔ Z) ≤ wt q (lat X) (lat (X ⊓ Y) ⊔ Z) := wt_mono le_rfl (by gcongr; simp) (lat_within_ball ..)
    nlinarith [score_sup_eq_add_excess_sub q Z p x y]
  closed c := by
    have : Continuous fun X : K.Sub ι => wt q (lat X) Z := LipschitzWith.continuous <| .of_le_add_mul' q.unit fun X Y => by
      have := q.unit_pos
      grw [wt_triangle q (lat X) (lat Y) Z, wt_lat_le q X (le_sup_left : lat Y ≤ lat Y ⊔ Z), excess_le_dist₂, add_comm]
    exact (k.closed ι).inter (isClosed_le continuous_const (continuous_rk.sub (continuous_const.mul this)))
  bounded := ⟨Nat.card ι, fun X _ => (sub_le_self _ (mul_nonneg h (wt_nonneg ..))).trans (rk_le_card X)⟩

section
variable (k q Z) (h : 0 ≤ p)
include h

theorem best_mem : k (best k q Z p) := by rw [best]; exact (supermodular_penalizedRank q Z h).greatest.mem

variable {k}

theorem score_le_best (x : k X) : score q Z p X ≤ score q Z p (best k q Z p) := by rw [best]; exact (supermodular_penalizedRank q Z h).greatest.le x

theorem excess_best_le (x : k X) : exc X (best k q Z p) ≤ p * wt q (lat X) (lat (best k q Z p) ⊔ Z) := by
  linarith [score_sup_eq_add_excess_sub q Z p x (best_mem k q Z h), score_le_best q Z h (k.sup x (best_mem k q Z h))]

theorem mul_wt_le_excess_optimal (x : k X) : p * wt q (lat (best k q Z p)) (lat X ⊔ Z) ≤ exc (best k q Z p) X := by
  have m := best_mem k q Z h
  have e := score_sup_eq_add_excess_sub q Z p m (k.inf m x)
  rw [sup_inf_self, excess_of_ge₂ inf_le_left, ← excess_eq_rank_sub_rank_inf₂] at e
  have := wt_mono (q := q) (le_refl (lat (best k q Z p))) (sup_le_sup_right (lat_mono (inf_le_right (a := best k q Z p) (b := X))) Z)
  nlinarith [score_le_best q Z h (k.inf m x)]

variable {q Z}

theorem le_best (x : k X) (l : p * wt q (lat X) (lat (best k q Z p) ⊔ Z) ≤ exc X (best k q Z p)) : X ≤ best k q Z p := by
  have m := best_mem k q Z h
  have : IsMaximiser (k ·) (score q Z p) (X ⊔ best k q Z p) := ⟨k.sup x m, fun _ y => by linarith [score_le_best q Z h y, score_sup_eq_add_excess_sub q Z p x m]⟩
  exact le_sup_left.trans (this.le_greatestMax.trans_eq (by rw [best]))

theorem map_best_le {f : Mat ι κ} {Z' : K.Mod κ} (z : Z.map f ≤ Z') (l : p ≤ p') : (best k q Z p').map f ≤ best k q Z' p := by
  have m := best_mem k q Z (h.trans l)
  have a := mul_wt_le_excess_optimal q Z (h.trans l) (k.comap (f := f) (best_mem k q Z' h))
  refine le_best h (k.map m) (le_trans (mul_le_mul l ?_ (wt_nonneg ..) (h.trans l)) (a.trans_eq (exc_map_eq_exc_comap₂ ..).symm))
  rw [IsConst.lat_map f m]
  refine le_trans (wt_mono le_rfl ?_ (by within)) (wt_map_le q f (lat _) _ (lat_within_ball ..))
  grw [Lin.Sub.map_sup, z, lat_map_le, (gc f).l_u_le]

theorem best_mono {Z' : K.Mod ι} (z : Z ≤ Z') (l : p ≤ p') : best k q Z p' ≤ best k q Z' p := by
  simpa using map_best_le (k := k) (q := q) h (f := 1) ((Lin.Sub.map_one Z).trans_le z) l

theorem perm_best (g) : perm g (best k q Z p) = best k q (move g Z) p := by
  have e (g) (Z : K.Mod ι) (X) : score q (move g Z) p (perm g X) = score q Z p X := by rw [score, score, ← move_lat, wt_move, Emb.rk_eq]
  have l (g) (Z : K.Mod ι) : perm g (best k q Z p) ≤ best k q (move g Z) p := by
    conv_rhs => rw [best]
    refine IsMaximiser.le_greatestMax ⟨k.perm_mem g (best_mem k q Z h), fun Y y => ?_⟩
    simpa [← e g Z] using score_le_best q Z h (k.perm_mem g⁻¹ y)
  exact (l g Z).antisymm (by simpa using (perm g).mono (l g⁻¹ (move g Z)))

theorem on_best {S : Set Site} (o : Lies S Z) : On S (best k q Z p) :=
  o.imp fun _ ⟨s, c, f⟩ => ⟨s, c, fun g e => by rw [perm_best h, f g e]⟩

theorem best_pow (I : K.Mod Unit) : best k q (I.pow ι) p = (best k q I p).pow ι := by
  classical
  have := Fintype.ofFinite ι
  refine le_antisymm (fun x m => mem_pow.2 fun i => map_le_iff.1 (map_best_le h (f := .pull fun _ => i)
    (map_le_iff.2 fun x m => mem_comap.2 (by simpa using mem_pow.1 m i)) le_rfl) m |> fun h => by simpa using h) fun x m => ?_
  rw [← Finset.univ_sum_single x]
  refine sum_mem fun i _ => ?_
  have e {M : Type} [AddCommGroup M] (v : Unit → M) : (Mat.extend fun _ : Unit => i).app v = Pi.single i (v ()) := by
    ext j; simp [Function.extend_def, Pi.single_apply, eq_comm]; split <;> rfl
  refine map_best_le h (f := .extend fun _ : Unit => i) (Z := I) (map_le_iff.2 fun v m => ?_) le_rfl ⟨_, mem_pow.1 m i, e _⟩
  rw [Lin.Sub.mem_comap, e, mem_pow]; intro j
  by_cases n : j = i <;> simp [n, m]

end

variable {P A T : K.Sub Unit}

variable (k q) in
def value (P : K.Sub Unit) (p : ℝ) : ℝ := p * wt q (lat (best k q (sub P) p)) (sub P)

theorem value_perm (h : 0 ≤ p) (g) : value k q (perm g P) p = value k q P p := by
  rw [value, value, ← move_sub, ← perm_best h, ← move_lat, wt_move]

theorem value_sup (h : 0 ≤ p) (i : Indep P A) : value k q (P ⊔ A) p =
    (1 - rk A) * value k q P p + p * wt q (lat (best k q (sub (P ⊔ A)) p)) (lat (best k q (sub P) p) ⊔ sub (P ⊔ A)) := by
  obtain ⟨S, o, a⟩ := i
  have e := wt_sup q (lat (best k q (sub (P ⊔ A)) p)) (lat (best k q (sub P) p)) (sub (P ⊔ A))
  rw [sup_eq_left.2 (lat_mono (best_mono h (sub.mono le_sup_left) le_rfl))] at e
  have t := wt_target q (lies_lat.2 (on_best (k := k) (q := q) h (lies_sub.2 o))) (lies_sub.2 o) a (lat_within_ball ..)
  rw [← Hom.map_sup] at t
  rw [value, value, e, t]; ring

theorem value_le (h : 0 ≤ p) {R : K.Sub Unit} (r : k R) : value k q P p ≤ 1 - rk R + p * q.unit * exc R P := by
  have := score_le_best q (sub P) h r
  simp only [score, value] at this ⊢
  nlinarith [wt_lat_le q R (lat_le_sub P), rk_le_one (best k q (sub P) p)]

omit [IsConst k] in
theorem value_mul : value k q P (q.val * p) = p * wt q (twist 1 (lat (best k q (sub P) (q.val * p)))) (sub P) := by
  have := wt_twist q 1 (lat (best k q (sub P) (q.val * p))) (sub P)
  rw [Int.cast_one, twist_sub, zpow_one] at this
  rw [this, value]; ring

theorem value_bot : value k q ⊥ q.unit⁻¹ = 1 := by
  have := q.unit_pos
  rw [value, top_unique (le_best (by positivity) k.top ((inv_mul_le_iff₀ this).2 (wt_lat_le q _ le_sup_left)))]
  simp [wt_ball, this.ne']

variable (k) in
def Shifts (T : K.Sub Unit) : Prop := ∃ E, k E ∧ lat E ⊔ sub T = ball 1 ⊔ sub T

theorem Shifts.perm (s : Shifts k T) (g) : Shifts k (perm g T) :=
  have ⟨_, m, e⟩ := s; ⟨_, k.perm_mem g m, by simpa using congr(move g $e)⟩

theorem Shifts.le_value (s : Shifts k T) (h : 0 ≤ p) (i : Indep P T) :
    (1 - rk T) * (p * wt q (twist 1 (lat (best k q (sub P) (q.val * p))) ⊔ lat (best k q (sub P) p)) (sub P)) ≤ value k q (P ⊔ T) p := by
  obtain ⟨S, U, c, -, d, o, t⟩ := i.exists_countable
  replace t : On Sᶜ T := On.compl t d
  obtain ⟨E, F, me, mf, oe, of, cp, e⟩ : ∃ E F, k E ∧ k F ∧ On Sᶜ E ∧ On Sᶜ F ∧ IsCompl E F ∧ lat E ⊔ sub T = ball 1 ⊔ sub T := by
    obtain ⟨E, m, e⟩ := s
    obtain ⟨F, m', cp⟩ := (IsConst.rich (k := k)).exists_isCompl (le_baseConstantPart m)
    obtain ⟨g, f, o⟩ := exists_perm_off_family c (X := fun _ : Unit => T) (fun _ => t) ![E, F]
    refine ⟨_, _, k.perm_mem g m, k.perm_mem g m', o 0, o 1, .of_eq ?_ ?_, by simpa [f ()] using congr(move g $e)⟩
    · simp [← Hom.map_inf, cp.inf_eq_bot]
    · simp [← Hom.map_sup, cp.sup_eq_top]
  have h' := mul_nonneg q.pos.le h
  have m := best_mem k q (sub P) h'
  have r := on_best (k := k) (q := q) h' (lies_sub.2 o)
  have r₁ := on_best (k := k) (q := q) h (lies_sub.2 o)
  have m' := best_mem k q (sub (P ⊔ T)) h
  have key := @mul_wt_le_excess_optimal K _ _ Unit _ k q
  generalize hR : best k q (sub P) (q.val * p) = R at *
  have split {Q : K.Sub Unit} (o : On S Q) : Q = Q ⊓ E ⊔ Q ⊓ F := by rw [← Indep.inf_sup (by sites) (by sites), cp.sup_eq_top, inf_top_eq]
  have le : R ⊓ E ≤ best k q (sub (P ⊔ T)) p := by
    refine le_best h (k.inf m me) ?_
    generalize best k q (sub (P ⊔ T)) p = R' at *
    have mx := k.inf (k.inf m me) m'
    have a := hR ▸ mul_wt_le_excess_optimal q (sub P) h' (k.sup mx (k.inf m mf))
    have b := excess_sup_right_le (R ⊓ E) (R ⊓ E ⊓ R') (R ⊓ F)
    rw [← split r, excess_of_ge₂ (inf_le_left (b := R')), ← excess_eq_rank_sub_rank_inf₂] at b
    refine le_trans ?_ (a.trans b)
    have tw := wt_twist q 1 (lat R) (lat (R ⊓ E ⊓ R' ⊔ R ⊓ F) ⊔ sub P)
    rw [zpow_one, Int.cast_one] at tw
    rw [mul_comm q.val, mul_assoc, ← tw]
    refine mul_le_mul_of_nonneg_left (wt_le_of_len (fun n => ?_) (lat_within_ball ..) (by within)) h
    obtain ⟨n, rfl⟩ : ∃ m, n = 1 + m := ⟨n - 1, by simp⟩
    conv_rhs => rw [← twist_ball, ← Hom.map_sup, len_twist 1 (lat R) _ (by within)]
    refine le_trans ?_ (len_mono_left (lat_mono (inf_le_left (b := E))) _ (by within))
    have low : lat (R ⊓ E ⊓ R' ⊔ R ⊓ F) ⊔ sub P ⊔ ball n ≤ (lat (R ⊓ E ⊓ R') ⊔ sub (P ⊓ E) ⊔ twist n (lat E)) ⊔ sub F := by
      have b : (ball n : K.Mod Unit) = twist n (lat E) ⊔ twist n (lat F) := by rw [← Hom.map_sup, ← lat_sup_const me mf, cp.sup_eq_top]; simp
      have := congr(sub $(split o))
      rw [Hom.map_sup] at this
      have : twist n (lat F) ≤ sub F := by simp
      have : lat (R ⊓ F) ≤ sub F := by simp
      have : sub (P ⊓ F) ≤ sub F := sub.mono inf_le_right
      rw [lat_sup_const mx (k.inf m mf)]; order
    have cut := (inf_le_inf_right (sub E) low).trans_eq (sup_inf_assoc_of_le _ (by simp [inf_le_of_left_le]))
    rw [← Hom.map_inf, cp.symm.inf_eq_bot, Lax.map_bot, sup_bot_eq] at cut
    conv_rhs => rw [← len_inf_of_le (lat_le_sub_iff.2 (inf_le_right (a := R) (b := E)))]
    refine len_mono_right _ (cut.trans ?_) (.inf (by within) (.of_le (by simp)))
    have : twist n (lat E) ≤ ball (1 + n) ⊔ sub T := by simpa [add_comm] using (twist n).mono (le_sup_left.trans e.le)
    grw [this, inf_le_right (b := R'), inf_le_left (a := P), Hom.map_sup]; order
  have wt := wt_target q (I := twist 1 (lat R) ⊔ lat (best k q (sub P) p)) (by sites) (lies_sub.2 o) t
  rw [value, mul_left_comm, ← wt, ← Hom.map_sup]; gcongr
  refine (wt_triangle q _ (lat (best k q (sub (P ⊔ T)) p)) _ (by within)).trans_eq (add_eq_right.2 (wt_of_le (sup_le ?_
    (le_sup_of_le_left (lat_mono (best_mono h (sub.mono le_sup_left) le_rfl))))))
  have : lat R * ball 1 ≤ lat R * (lat E ⊔ sub T) := mul_le_mul_of_apart le_rfl (le_sup_left.trans e.ge)
  rw [mul_sup_eq, lat_mul_lat, mul_ball_eq, mul_sub_eq] at this
  exact this.trans (sup_le_sup (lat_mono le) (sub.mono (by order)))

end SteinbergForms.Absolute.Flat

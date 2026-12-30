import Gln.GaussianModel.Foundations.Laurent.TwoVariables.PartialHomomorphisms
import Gln.GaussianModel.Foundations.Laurent.Transport.Compression

noncomputable section
namespace GaussianFoundations.Laurent
open Set Function Filter Topology MeasureTheory Label Ser
variable {K : Type} [OpField K] {T : Type*} [mT : MeasurableSpace T] {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G]
  {a b c : Frame} {ε : ℝ}

namespace Ser
variable {E X W : Ser K}

theorem exists_adic_limit {f : ℕ → Ser K} (h : ∀ n : ℕ, f (n + 1) - f n ∈ Val (n + 1)) : ∃ X, ∀ n : ℕ, X - f n ∈ Val (n + 1) := by
  have c : Converges fun n => f (n + 1) - f n := .of_linear (a := 1) one_pos (by simpa)
  refine ⟨f 0 + ∑ₜ n, (f (n + 1) - f n), fun n => ?_⟩
  convert c.sub_sum (a := n + 1) (.range n) fun i l => Val.mono (h i) (by simpa using l) using 1
  rw [Finset.sum_range_sub]; abel

theorem commute_of_val (h : ∀ n : ℕ, ∃ Y, Commute W Y ∧ X - Y ∈ Val n) : Commute W X := eq_of_val fun m => rk_le_zero.1 <| by
  have l := (tendsto_rk_atBot W).comp (tendsto_atBot_add_const_left _ (m : ℝ) (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))
  refine ge_of_tendsto' (add_zero (0 : ℝ) ▸ l.add l) fun n => ?_
  obtain ⟨Y, c, v⟩ := h n
  rw [show W * X - X * W = W * (X - Y) - (X - Y) * W by simp [mul_sub, sub_mul, c.eq]]
  exact (rk_sub_le ..).trans (add_le_add (rk_mul_val v (by simp)) (rk_val_mul v (by simp)))

structure NearIdem (E : Ser K) : Prop where
  val : E ∈ Val 0
  error : E * E - E ∈ Val 1

structure Lifts (E X : Ser K) : Prop extends NearIdem E where
  idem : X * X = X
  near : X - E ∈ Val 1
  approx {S : Subring (Ser K)} : E * E - E ∈ S → ∀ n : ℕ, ∃ y ∈ S, X - (E + (E + E - 1) * y) ∈ Val n

theorem NearIdem.exists_lift (h : NearIdem E) : ∃ X, Lifts E X := by
  obtain ⟨N, def_N⟩ : ∃ N : Ser K → Ser K, ∀ e, N e = e * e - e := ⟨_, fun _ => rfl⟩
  obtain ⟨e, rfl, s⟩ : ∃ e : ℕ → Ser K, e 0 = E ∧ ∀ n, e (n + 1) = e n - (e n + e n - 1) * N (e n) :=
    ⟨Nat.rec E fun _ e => e - (e + e - 1) * N e, rfl, fun _ => rfl⟩
  have r n : N (e (n + 1)) = N (e n) * N (e n) * (N (e n) + N (e n) + N (e n) + N (e n) - 1 - 1 - 1) := by simp only [s, def_N]; noncomm_ring
  have v (n : ℕ) : e n ∈ Val 0 ∧ N (e n) ∈ Val (n + 1) := by
    induction n with
    | zero => simpa [def_N] using And.intro h.val h.error
    | succ n q =>
      have z : N (e n) ∈ Val 0 := Val.mono q.2 (by positivity)
      have := q.1
      exact ⟨by rw [s]; val, r n ▸ Val.mul_right (Val.mul_le q.2 q.2 (by simp)) (by val)⟩
  obtain ⟨X, l⟩ := exists_adic_limit (f := e) fun n => by obtain ⟨_, _⟩ := v n; rw [s, sub_sub_cancel_left]; val
  have x : X ∈ Val 0 := by simpa using add_mem (Val.mono (b := 0) (l 0) (by simp)) h.val
  refine ⟨X, h, eq_of_val fun n => ?_, by simpa using l 0, fun {S} m n => ?_⟩
  · rw [show X * X - X = X * (X - e n) + (X - e n) * (e n - 1) + N (e n) by rw [def_N]; noncomm_ring]
    have := l n; obtain ⟨_, _⟩ := v n; val
  suffices N (e n) ∈ S ∧ ∃ y ∈ S, e n = e 0 + (e 0 + e 0 - 1) * y from let ⟨y, j, k⟩ := this.2; ⟨y, j, k ▸ Val.mono (l n) (by simp)⟩
  induction n with
  | zero => exact ⟨def_N _ ▸ m, 0, by simp⟩
  | succ n q =>
    obtain ⟨k, y, j, q⟩ := q
    refine ⟨r n ▸ ?_, y - (1 + y + y) * N (e n), ?_, by rw [s]; generalize N (e n) = x; rw [q]; noncomm_ring⟩ <;>
      repeat' with_reducible first | assumption | apply S.mul_mem | apply S.add_mem | apply S.sub_mem | apply S.one_mem

theorem Lifts.integral (h : Lifts E X) : X ∈ Val 0 := by simpa using add_mem (Val.mono h.near zero_le_one) h.val

theorem Lifts.commute (h : Lifts E X) (c : Commute W E) : Commute W X := commute_of_val fun n => by
  obtain ⟨y, m, v⟩ := h.approx (S := .centralizer {W}) (by simpa [Subring.mem_centralizer_iff] using ((c.mul_right c).sub_right c).eq) n
  exact ⟨_, c.add_right (((c.add_right c).sub_right (.one_right _)).mul_right (m W rfl)), v⟩

theorem idem_ext (i : E * E = E) (j : X * X = X) (h : E ∈ Val 0) (k : X ∈ Val 0) (c : Commute E X) (e : coeff 0 E = coeff 0 X) : E = X := by
  simpa [e, sub_eq_zero] using (rank_coeff_sub i j h k c).symm

end Ser

theorem Label.exists_approx (u : Label K T) {𝒜 : Set (Set T)} (gen : mT = .generateFrom 𝒜) (pi : IsPiSystem 𝒜) {S : AddSubgroup K} (one : 1 ∈ S)
    (h : ∀ A ∈ 𝒜, u A ∈ S) {B} (b : MeasurableSet B) (p : 0 < ε) : ∃ A, u A ∈ S ∧ ‖u B - u A‖ < ε := by
  have me {A} (a : A ∈ 𝒜) : MeasurableSet A := gen.ge _ (.basic _ a)
  let Q := Subring.closure (u '' 𝒜)
  have le {x} (q : x ∈ Q) : x ∈ S := (AddSubgroup.closure_le S).2 (fun x m => by
    suffices x = 0 ∨ x = 1 ∨ x ∈ u '' 𝒜 by obtain rfl | rfl | ⟨A, a, rfl⟩ := this; exacts [S.zero_mem, one, h A a]
    induction m using Submonoid.closure_induction_left with
    | one => simp
    | mul_left x k y _ q =>
      obtain rfl | rfl | ⟨B, b, rfl⟩ := q; · simp
      · simp only [mul_one, k, or_true]
      obtain ⟨A, a, rfl⟩ := k
      rw [u.mul (me a) (me b)]
      exact (A ∩ B).eq_empty_or_nonempty.imp (by simp +contextual) fun n => .inr ⟨_, pi A a B b n, rfl⟩) (Subring.mem_closure_iff.1 q)
  have alg : IsSetAlgebra {A | MeasurableSet A ∧ u A ∈ Q} := ⟨by simp, fun A a => ⟨a.1.compl, u.compl a.1 ▸ sub_mem Q.one_mem a.2⟩,
    fun A B a b => ⟨a.1.union b.1, u.union a.1 b.1 ▸ sub_mem (add_mem a.2 b.2) (mul_mem a.2 b.2)⟩⟩
  obtain ⟨A, a, l⟩ := (Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite u.law alg <| le_antisymm
    (gen.le.trans (MeasurableSpace.generateFrom_mono fun A a => ⟨me a, Subring.subset_closure ⟨A, a, rfl⟩⟩))
    (MeasurableSpace.generateFrom_le fun _ a => a.1)).approx B b (by simp) ε p
  exact ⟨A, le a.2, u.rank_sub b a.1 ▸ ENNReal.toReal_lt_of_lt_ofReal l⟩

namespace Cover

section
variable {Y Y' : Cover K G} {m : Link K G} {x : K}

def Respects (Y : Cover K G) (a : Frame) (x : K) : Prop := ∀ ⦃c⦄, c ⫫ a → c ⫫ x → ∀ B, Commute x (Y a c B)

theorem respects_of (ca : c ⫫ a) (cx : c ⫫ x) (h : ∀ B, Commute x (Y a c B)) : Y.Respects a x := fun d da dx B => by
  obtain ⟨g, e, rfl⟩ := Frame.exists_perm₁ (apart_prod.2 ⟨ca, cx⟩) (apart_prod.2 ⟨da, dx⟩)
  simp only [Prod.smul_mk, Prod.mk.injEq] at e
  simpa only [smul_mul', ← Label.smul_apply, Y.smul, e, commute_iff_eq] using congrArg (g • ·) (h B).eq

theorem respects_of_apart (h : x ⫫ a) : Y.Respects a x := fun _ _ _ _ => Apart.commute (by apart)

theorem Respects.commute (h : Y.Respects a x) (ca : c ⫫ a) (cx : c ⫫ x) (B) : Commute x (Y c a B) :=
  Y.inv_apply ▸ Label.In.inv (S := {y | Commute x y}) (h ca cx) B

theorem Respects.copy (h : Y.Respects a x) (g : Sym) : Y.Respects (g • a) (g • x) := (MulAction.surjective g).forall.2 fun c ca cx B => by
  simpa only [smul_mul', ← Label.smul_apply, Y.smul, commute_iff_eq] using congrArg (g • ·) (h (smul_apart_smul.1 ca) (smul_apart_smul.1 cx) B).eq

theorem IsIso.respects_left (h : Y.IsIso Y' m) (ab : a ⫫ b) (B) : Y.Respects a (m a b B) := by
  obtain ⟨c, f⟩ := Frame.exists_fresh (a, b); obtain ⟨ca, cb⟩ := apart_prod.1 f
  exact respects_of ca (by apart) (h.commute_first Y.isIso ab ca.symm cb.symm B)

theorem IsIso.respects_right (h : Y.IsIso Y' m) (ab : a ⫫ b) (B) : Y'.Respects b (m a b B) := by
  simpa using Label.In.inv (S := {y | Y'.Respects b y}) (h.inv.respects_left ab.symm) B

theorem IsIso.commute_of_respects (h : Y.IsIso Y' m) (ab : a ⫫ b) (p : Y.Respects a x) (q : Y'.Respects b x) (B) : Commute x (m a b B) := by
  obtain ⟨c, f⟩ := Frame.exists_fresh (a, b, x); simp only [apart_prod] at f; obtain ⟨ca, cb, cx⟩ := f
  have mul {u v : Label K G} (h : ∀ B, Commute x (u B)) (k : ∀ B, Commute x (v B)) B : Commute x ((u * v) B) :=
    in_mul (S := (Subring.centralizer {x}).toAddSubgroup) (isClosed_centralizer _) (fun A B _ e => e ▸ (h A).mul_right (k B)) B x rfl
  rw [← (h.left (b := c.fst) (by apart) ab (by apart)).eq, ← (h.right (b := c.snd) (by apart) (by apart) (by apart)).eq]
  exact mul (p (by apart) (by apart)) (mul (fun _ => Apart.commute (by apart)) (q.commute (by apart) (by apart))) B

end

variable {Z Z' : Cover (Ser K) G} {m : Link K G}

def liftSet (Z Z' : Cover (Ser K) G) (m : Link K G) : Set (Ser K) :=
  closure {X | ∃ E, Lifts E X ∧ ∀ S : AddSubgroup (Ser K), (∀ a b c d A B B', Z a c A * C (m c d B) * Z' d b B' ∈ S) → E ∈ S}

section
variable (p : Z.Poles 0) (q : Z'.Poles 0) (h : (Z.value atZero).IsIso (Z'.value atZero) m)
include p q h

theorem exists_near_lift (ab : a ⫫ b) (ca : c ⫫ a) (cb : c ⫫ b) (B) (pos : 0 < ε) : ∃ X ∈ liftSet Z Z' m, X * X = X ∧ X ∈ Val 0 ∧
    ‖m a b B - coeff 0 X‖ < ε ∧ ∀ W, (∀ A B B', Commute W (Z a c.fst A * C (m c.fst c.snd B) * Z' c.snd b B')) → Commute W X := by
  obtain ⟨P, x, y, z, e⟩ := h.exists_triple (c := c.fst) (d := c.snd) ab (by apart) (by apart) (by apart) (by apart) (by apart)
  let S := AddSubgroup.closure {X | ∃ A B B', Z a c.fst A * C (m c.fst c.snd B) * Z' c.snd b B' = X}
  have le {S' : AddSubgroup _} (k : ∀ A B B', Z a c.fst A * C (m c.fst c.snd B) * Z' c.snd b B' ∈ S') : S ≤ S' :=
    (AddSubgroup.closure_le _).2 fun _ ⟨_, _, _, e⟩ => e ▸ k ..
  have box {A B B'} (i : MeasurableSet A) (j : MeasurableSet B) (k : MeasurableSet B') : P ((A ×ˢ B') ×ˢ B) ∈ S.map (coeff 0) := by
    refine ⟨_, AddSubgroup.subset_closure ⟨A, B, B', rfl⟩, ?_⟩
    rw [coeff_zero_mul (by val) (by val), coeff_mul_C (by is_series), ← atZero_apply, ← atZero_apply, ← p.bounded.apply, ← q.bounded.apply,
      ← x, ← y, ← z, map_apply _ i, map_apply _ j, map_apply _ k, P.mul (i.preimage (by fun_prop)) (j.preimage (by fun_prop)),
      P.mul ((i.preimage (by fun_prop)).inter (j.preimage (by fun_prop))) (k.preimage (by fun_prop))]
    congr 1; ext; simp [and_right_comm]
  obtain ⟨A, ⟨E, s, r⟩, l⟩ : ∃ A, P A ∈ S.map (coeff 0) ∧ ‖m a b B - P A‖ < ε := by
    by_cases me : MeasurableSet B; swap; · exact ⟨∅, by rw [P.empty]; exact zero_mem _, by simpa [Label.junk _ me]⟩
    have s := isCountablySpanning_measurableSet (α := G); have i := MeasurableSpace.isPiSystem_measurableSet (α := G)
    rw [← e, map_apply _ me]
    refine P.exists_approx (generateFrom_eq_prod generateFrom_prod MeasurableSpace.generateFrom_measurableSet (s.prod s) s).symm ((i.prod i).prod i)
      (by simpa only [univ_prod_univ, P.univ] using box .univ .univ .univ) ?_ (me.preimage (by fun_prop)) pos
    rintro _ ⟨_, ⟨A, i, B', k, rfl⟩, B, j, rfl⟩; exact box i j k
  have v : E ∈ Val 0 := le (by intros; val) s
  obtain ⟨X, k⟩ := NearIdem.exists_lift ⟨v, mem_val_one.2 ⟨by val, by simp [coeff_zero_mul v v, r]⟩⟩
  refine ⟨X, subset_closure ⟨E, k, fun _ k => le (k _ _ _ _) s⟩, k.idem, k.integral, by rwa [Val.coeff_eq k.near (by simp), r], fun W w => k.commute ?_⟩
  exact le (S' := (Subring.centralizer {W}).toAddSubgroup) (fun _ _ _ _ e => e ▸ w ..) s W rfl

theorem exists_idem_lift (ab : a ⫫ b) (B) : ∃ X ∈ liftSet Z Z' m, X * X = X ∧ X ∈ Val 0 ∧ coeff 0 X = m a b B ∧ Z.Respects a X ∧ Z'.Respects b X ∧
    ∀ W, Z.Respects a W → Z'.Respects b W → Commute W X := by
  let Com (c : Frame) (W : Ser K) := ∀ A B B', Commute W (Z a c.fst A * C (m c.fst c.snd B) * Z' c.snd b B')
  have com {c W} (r : Z.Respects a W) (s : Z'.Respects b W) (_ : c ⫫ a) (_ : c ⫫ b) (_ : c ⫫ W) : Com c W := fun _ _ _ =>
    ((r (by apart) (by apart) _).mul_right (Apart.commute (by apart))).mul_right (s.commute (by apart) (by apart) _)
  have left {c d : Frame} (ca : c ⫫ a) (cb : c ⫫ b) (da : d ⫫ a) (db : d ⫫ b) (cd : c ⫫ d) A : Com c (Z a d A) :=
    com (Z.isIso.respects_left da.symm _) (respects_of_apart (by apart)) ca cb (by apart)
  have right {c d : Frame} (ca : c ⫫ a) (cb : c ⫫ b) (da : d ⫫ a) (db : d ⫫ b) (cd : c ⫫ d) A : Com c (Z' d b A) :=
    com (respects_of_apart (by apart)) (Z'.isIso.respects_right db _) ca cb (by apart)
  have two {c d : Frame} {X} (ca : c ⫫ a) (cb : c ⫫ b) (da : d ⫫ a) (db : d ⫫ b) (cd : c ⫫ d) (k : ∀ W, Com c W → Commute W X) : Com d X := fun _ _ _ =>
    (((k _ (left ca cb (by apart) (by apart) (by apart) _)).mul_left
      (k _ (com (respects_of_apart (by apart)) (respects_of_apart (by apart)) ca cb (by apart)))).mul_left
      (k _ (right ca cb (by apart) (by apart) (by apart) _))).symm
  obtain ⟨c, s, f⟩ := Frame.exists_family ℕ (a, b); simp only [apart_prod, forall_and] at f; obtain ⟨ca, cb⟩ := f
  choose E mem i v l k using fun n => exists_near_lift p q h ab (ca n) (cb n) B (Nat.one_div_pos_of_nat (n := n))
  have t : Tendsto (fun n => coeff 0 (E n)) atTop (𝓝 (m a b B)) := tendsto_iff_dist_tendsto_zero.2 <|
    squeeze_zero (fun _ => dist_nonneg) (fun n => (dist_eq_norm' ..).trans_le (l n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have d x y : dist (coeff 0 (E x)) (coeff 0 (E y)) = dist (E x) (E y) := by
    obtain rfl | n := eq_or_ne x y; · simp
    simpa only [dist_eq_norm] using rank_coeff_sub (i x) (i y) (v x) (v y) (k y _ (two (ca x) (cb x) (ca y) (cb y) (s n) (k x)))
  obtain ⟨X, lim⟩ := cauchySeq_tendsto_of_complete (u := E) (by simpa only [Metric.cauchySeq_iff, d] using t.cauchySeq)
  have all {W} (w : ∀ n, Com (c n) W) : Commute W X := tendsto_nhds_unique ((lim.const_mul W).congr fun n => k n W (w n)) (lim.mul_const W)
  have I : X * X = X := tendsto_nhds_unique ((lim.mul lim).congr i) lim
  have V := Val.of_tendsto lim (.of_forall v)
  have fresh (W : Ser K) : ∃ d : Frame, d ⫫ a ∧ d ⫫ b ∧ d ⫫ W ∧ ∀ n, d ⫫ c n := by simpa only [apart_prod, Frame.apart_pi] using Frame.exists_fresh (a, b, W, c)
  obtain ⟨d, da, db, dx, dc⟩ := fresh X
  refine ⟨X, isClosed_closure.mem_of_tendsto lim (.of_forall mem), I, V, tendsto_nhds_unique (tendsto_coeff lim (.of_forall v) 0) t,
    respects_of da dx fun A => (all fun n => left (ca n) (cb n) da db (dc n).symm A).symm, respects_of db dx ?_, fun W r r' => ?_⟩
  · exact Z'.inv_apply ▸ Label.In.inv (S := {y | Commute X y}) fun A => (all fun n => right (ca n) (cb n) da db (dc n).symm A).symm
  obtain ⟨d, da, db, dw, dc⟩ := fresh W
  refine (isClosed_eq (f := (W * ·)) (g := (· * W)) (by fun_prop) (by fun_prop)).closure_subset (Metric.mem_closure_iff.2 fun ε pos => ?_)
  obtain ⟨X', -, i', v', l', k'⟩ := exists_near_lift p q h ab da db B pos
  refine ⟨X', k' W (com r r' da db dw), ?_⟩
  rwa [dist_eq_norm, ← rank_coeff_sub I i' V v' (all fun n => two da db (ca n) (cb n) (dc n) k').symm,
    tendsto_nhds_unique (tendsto_coeff lim (.of_forall v) 0) t]

theorem exists_lift : ∃ M, Z.IsIso Z' M ∧ M.value atZero = m ∧ M.EntryIdempotentsMem (liftSet Z Z' m) := by
  choose! f mem i v e ra rb k using fun a b (ab : a ⫫ b) B => exists_idem_lift p q h ab B
  have c {a b} (ab : a ⫫ b) A B : Commute (f a b A) (f a b B) := k a b ab B _ (ra a b ab A) (rb a b ab A)
  have lab a b (ab : a ⫫ b) : ∃ u : Label (Ser K) G, ∀ B, u B = f a b B := by
    specialize i a b ab; specialize v a b ab; specialize e a b ab; specialize c ab
    refine ⟨⟨f a b, (m a b).law, fun x y => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩, fun _ => rfl⟩
    · exact idem_ext (by rw [(c ..).mul_mul_mul_comm, i, i]) (i _) (Val.mul_left (v _) (v _)) (v _) ((c ..).mul_left (c ..))
        (by simp [coeff_zero_mul, v, e, Label.mul _ x y])
    · exact idem_ext (i _) (IsIdempotentElem.one_sub (i _)) (v _) (sub_mem Val.one (v _)) (.sub_right (.one_right _) (c ..)) (by simp [e, Label.compl _ x])
    · rw [← rank_coeff_idem (i _) (v _), e, Label.rank _ x]
    · exact idem_ext (i _) (mul_zero _) (v _) (zero_mem _) (.zero_right _) (by simp [e, Label.junk _ x])
  choose! u eq using lab
  obtain ⟨M, d⟩ : ∃ M : Link (Ser K) G, ∀ {a b}, a ⫫ b → ∀ B, M a b B = f a b B := by
    refine ⟨.of u fun g a b ab => Label.ext fun B _ => ?_, fun ab => by simp [ab, eq]⟩
    have s := ab.smul g
    rw [Label.smul_apply, eq _ _ ab, eq _ _ s]
    exact idem_ext (by rw [← smul_mul', i _ _ ab]) (i _ _ s _) (Val.copy (v _ _ ab _)) (v _ _ s _) (k _ _ s _ _ ((ra _ _ ab _).copy g) ((rb _ _ ab _).copy g))
      (by rw [coeff_smul (Val.series (v _ _ ab _)), e _ _ ab, e _ _ s, ← m.smul]; rfl)
  have o : M.Poles 0 := Link.in_of_apart fun a b ab B => by simpa [d ab] using v a b ab B
  have r : M.value atZero = m := Link.ext fun a b ab => (o a b).bounded.value_eq fun B _ => by simp [d ab, e _ _ ab]
  have mul {x y z : Label (Ser K) G} (p : x.Poles 0) (q : y.Poles 0) (r : z.Poles 0) (xy : x.Commute y) (xz : x.Commute z) (yz : y.Commute z)
      (h : IsMul (x.value atZero) (y.value atZero) (z.value atZero)) : IsMul x y z :=
    ⟨xy, (p.bounded.mul q.bounded).eq_of_value r.bounded contracts_atZero (xz.mul_left yz) ((p.bounded.value_mul q.bounded xy).trans h.eq)⟩
  have com {a b} (ab : a ⫫ b) {w : Label (Ser K) G} (x : ∀ B, Z.Respects a (w B)) (y : ∀ B, Z'.Respects b (w B)) : w.Commute (M a b) :=
    fun A B => d ab B ▸ k a b ab B _ (x A) (y A)
  replace ra {a b} (ab : a ⫫ b) B : Z.Respects a (M a b B) := d ab B ▸ ra a b ab B
  replace rb {a b} (ab : a ⫫ b) B : Z'.Respects b (M a b B) := d ab B ▸ rb a b ab B
  obtain ⟨hl, hr⟩ := h
  rw [p.bounded.toLink_value, ← r] at hl; rw [q.bounded.toLink_value, ← r] at hr
  refine ⟨M, ⟨fun a b c ab ac bc => mul (p _ _) (o _ _) (o _ _) ?_ ?_ ?_ (hl ab ac bc), fun a b c ab ac bc => mul (o _ _) (q _ _) (o _ _) ?_ ?_ ?_ (hr ab ac bc)⟩,
    r, Link.in_of_apart fun a b ab B => d ab B ▸ mem a b ab B⟩
  · exact fun A B => ((ra bc B).commute ab (by apart) A).symm
  · exact com ac (Z.isIso.respects_left ab) fun _ => respects_of_apart (by apart)
  · exact com ac (fun _ => respects_of_apart (by apart)) (rb bc)
  · exact fun A => rb ab A bc.symm (by apart)
  · exact com ac (ra ab) fun _ => respects_of_apart (by apart)
  · exact com ac (fun _ => respects_of_apart (by apart)) (Z'.isIso.respects_right bc)

end

theorem IsIso.eq_of_atZero {M N} (i : Z.IsIso Z' M) (j : Z.IsIso Z' N) (p : Z.Poles 0) (q : Z'.Poles 0) (e : M.value atZero = N.value atZero) : M = N :=
  i.eq_of_value j contracts_atZero (i.poles_zero p q).bounded (j.poles_zero p q).bounded e

theorem iso_iff_atZero (p : Z.Poles 0) (q : Z'.Poles 0) : Z ≋ Z' ↔ Z.value atZero ≋ Z'.value atZero :=
  ⟨fun ⟨_, i⟩ => (i.value (i.poles_zero p q).bounded).iso, fun ⟨_, i⟩ => (exists_lift p q i).imp fun _ h => h.1⟩

theorem Poles.iso_atZero (p : Z.Poles 0) : Z ≋ (Z.value atZero).image C := (iso_iff_atZero p (poles_C _)).2 (by simp)

end Cover
end GaussianFoundations.Laurent

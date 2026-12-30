import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Cuts.SubmoduleHull
import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Koszul.Pencil
import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Koszul.LongExactSequence

noncomputable section

namespace SteinbergRankThree.Picard.Slices
open GaussianFoundations Lin.Map

variable {ι S : Type} [Fintype ι] [DecidableEq ι] [CommRing S] {D d a c m e : ι → ℕ} {R : Pencils ι S} {E : Graded R.sec D} {s : S}
  {A A' B B' F : (ι → ℕ) → E.L.Sub Unit} {T : Finset ((ι → ℕ) × S)} {r : ℕ}

variable (T r) in
def Sliced (A B : (ι → ℕ) → E.L.Sub Unit) : Prop := ∃ Y : List (Graded R.sec D), (∀ P ∈ Y, P.Regular R.x ∧ P.Kills 0 R.ϖ ∧ P.IsPrime T r) ∧
  ∀ a ≤ D, (Y.map (·.rank a)).sum = rk (A a) - rk (B a)

theorem Sliced.trans : Sliced T r A F → Sliced T r F B → Sliced T r A B := fun ⟨Y, h, p⟩ ⟨Z, k, q⟩ =>
  ⟨Y ++ Z, List.forall_mem_append.2 ⟨h, k⟩, fun a l => by simp [p a l, q a l]⟩

theorem Sliced.of_eq (h : ∀ a ≤ D, A a = B a) : Sliced T r A B := ⟨[], by simp, fun a l => by simp [h a l]⟩

theorem Maps.mono (h : Maps A B c s) (p : ∀ a ≤ D, A' a ≤ A a) (q : ∀ a ≤ D, B a ≤ B' a) : Maps A' B' c s := fun a b e l =>
  (image_mono _ (p a (le_self_add.trans (e.trans_le l)))).trans ((h e l).trans (q b l))

variable [Complete E.L] {δ t ε : ℝ} {H : Heart R E d δ}

namespace Heart

abbrev Nice.quot (h : H.Nice t A) (k : H.Nice t B) : Graded R.sec D :=
  Graded.Sub.quot (E := E) ⟨A, by simp [H.bot_eq], H.le_top h.good, fun e l s m => h.stable ⟨_, e, s⟩ l (mem_image.2 ⟨_, m, rfl⟩)⟩
    ⟨A ⊓ B, by simp [H.bot_eq], fun a => inf_le_left.trans (H.le_top h.good a), fun e l s m =>
      ⟨h.stable ⟨_, e, s⟩ l (mem_image.2 ⟨_, m.1, rfl⟩), k.stable ⟨_, e, s⟩ l (mem_image.2 ⟨_, m.2, rfl⟩)⟩⟩ inf_le_left

theorem Nice.kills_iff (h : H.Nice t A) (k : H.Nice t B) (m : s ∈ R.sec c) : (h.quot k).Kills c s ↔ Maps A B c s :=
  ⟨fun p a _ e l => image_le_iff.2 fun y i => mem_preimage.2 (e ▸ (p a (e ▸ l) y i).2),
    fun p _ l y i => le_inf (h.stable ⟨c, rfl, m⟩ l) (p rfl l) (mem_image.2 ⟨y, i, rfl⟩)⟩

theorem Good.regular (g : H.Good F) {P : E.Sub} (eq : ∀ a ≤ D, P.obj a = F a) : P.graded.Regular R.x := fun k =>
  (Graded.exact_iff_short _ (R.x_mem k)).2 fun a l => by
    have s := (H.regular k).short (R.x_mem k) rfl rfl l
    have l' := le_self_add.trans l
    refine ⟨fun x m => s.inj x (P.le_top _ m), fun y p z q e => ?_, fun w m => ?_⟩
    · obtain ⟨x, m, u, v⟩ := s.mid y (P.le_top _ p) z (P.le_top _ q) e
      exact ⟨x, (eq a (le_self_add.trans l')).ge (H.saturated g l' m (eq _ l' ▸ Fin.forall_fin_two.2
        ⟨by simpa using sub_mem p (P.bot_le _ u), by simpa using sub_mem q (P.bot_le _ v)⟩)), u, v⟩
    · obtain ⟨_, p, _, q, rfl⟩ := Lin.Sub.mem_sup.1 (((eq _ l).trans (H.generated g l)).le m)
      obtain ⟨y, p, rfl⟩ := mem_image.1 p
      obtain ⟨z, q, rfl⟩ := mem_image.1 q
      exact ⟨y, (eq _ l').ge ‹_›, z, (eq _ l').ge ‹_›, by simp⟩

theorem Nice.regular (h : H.Nice t A) (k : H.Nice t B) (le : ∀ a ≤ D, B a ≤ A a) : (h.quot k).Regular R.x :=
  .quot (h.good.regular fun _ _ => rfl) (k.good.regular fun a l => inf_eq_right.2 (le a l)) R.x_mem

variable (sp : Spans E e) (l : m + m ≤ d) (w : d ≤ D) (d0 : 0 ≤ δ)
include sp l w d0

theorem Nice.split (h : H.Nice t A) (k : H.Nice t B) (le : ∀ a ≤ D, B a ≤ A a) (t0 : 0 ≤ t) (t1 : t + δ ≤ 1) (mem : s ∈ R.sec c) (p : c + e ≤ m) :
    ∃ F, H.Nice (t + δ) F ∧ (∀ a ≤ D, B a ≤ F a) ∧ (∀ a ≤ D, F a ≤ A a) ∧ Maps A F c s ∧
      ∀ c', ∀ s' ∈ R.sec c', m + c' ≤ d → Maps A B (c + c') (s * s') → Maps F B c' s' := by
  have md := le_self_add.trans l
  have cd := (le_self_add.trans p).trans md
  have cD := cd.trans w
  have hom : R.Hom 0 c s := ⟨c, zero_add c, mem⟩
  have low := ((h.low (b := 0) (by simp)).times_bot hom cd).sup_bot (k.low cd)
  obtain ⟨F, f⟩ := exists_hull sp l w p d0 t0 t1 low
  refine ⟨F, f.toNice, fun _ q => k.good.le f.good cD q (le_sup_right.trans f.le), fun _ q => f.good.le h.good w q <|
    f.bound (h.high le_rfl) (h.stable.gen_le w (sup_le (h.stable hom cD) (le c cD))), h.good.maps f.good mem (zero_add c) cD (le_sup_left.trans f.le),
    fun c' s' mem q kill => f.maps k.good k.stable mem q (k.high q) ?_⟩
  replace q : c + c' ≤ D := by grw [le_self_add.trans p, q, w]
  refine (image_sup ..).trans_le (sup_le ((Pencils.Hom.times_times ⟨c', rfl, mem⟩ hom q (H.le_top h.good 0)).trans_le ?_) (k.stable ⟨c', rfl, mem⟩ q))
  exact mul_comm s s' ▸ kill (zero_add _) q

variable (mem : ∀ s ∈ T, s.2 ∈ R.sec s.1 ∧ s.1 + e ≤ m) (long : m + r • m ≤ d)
include mem long

theorem Nice.sliced {U : Finset ((ι → ℕ) × S)} (h : H.Nice t A) (k : H.Nice t B) (le : ∀ a ≤ D, B a ≤ A a) (t0 : 0 ≤ t) (t1 : t + U.card * (r * δ) ≤ 1)
    (fibre : Maps A B 0 R.ϖ) (old : ∀ s ∈ T, s ∉ U → Maps A B s.1 s.2) : Sliced T r A B := by
  classical
  induction U using Finset.eraseInduction generalizing t A B with | H U ih
  have prod {L : List _} (i : ∀ s ∈ L, s ∈ T) : (L.map (·.2)).prod ∈ R.sec (L.map (·.1)).sum ∧ (L.map (·.1)).sum ≤ L.length • m := by
    induction L with
    | nil => simpa using R.one_mem
    | cons s L ih =>
      rw [List.forall_mem_cons] at i
      exact ⟨R.mul_mem (mem s i.1).1 (ih i.2).1, (add_le_add (le_self_add.trans (mem s i.1).2) (ih i.2).2).trans (succ_nsmul' ..).ge⟩
  by_cases prime : (h.quot k).IsPrime T r
  · exact ⟨[h.quot k], List.forall_mem_singleton.2 ⟨h.regular k le, (h.kills_iff k R.ϖ_mem).2 fibre, prime⟩, fun a l => by simp [Graded.rank, le a l]⟩
  unfold Graded.IsPrime at prime; push Not at prime
  obtain ⟨L, -, len, sub, kill, new⟩ := prime
  rw [h.kills_iff k (prod sub).1] at kill
  replace new (s) (i : s ∈ L) : s ∈ U := by_contra fun n => new s i ((h.kills_iff k (mem s (sub s i)).1).2 (old s (sub s i) n))
  replace t1 : t + L.length * δ + (U.card - 1) * (r * δ) ≤ 1 := by grw [len]; linarith
  induction L generalizing t A with
  | nil => exact .of_eq fun a p => le_antisymm ((times_one p (H.le_top h.good a)).ge.trans (kill rfl p)) (le a p)
  | cons s L next =>
    rw [List.forall_mem_cons] at sub new
    have card : ((U.erase s).card : ℝ) = U.card - 1 := Finset.cast_card_erase_of_mem new.1
    have p₁ : 0 ≤ (U.erase s).card * (r * δ) := by positivity
    have p₂ : 0 ≤ L.length * δ := by positivity
    rw [List.length_cons, Nat.cast_succ, ← card] at t1
    have up : t ≤ t + δ := by linarith
    replace len : L.length ≤ r := Nat.le_of_succ_le len
    obtain ⟨F, f, b, a, first, rest⟩ := h.split sp l w d0 k le t0 (by linarith) (mem s sub.1).1 (mem s sub.1).2
    refine (ih s new.1 (h.mono up) f a (t0.trans up) (by linarith) (fibre.mono (by simp) b) fun u i n => ?_).trans <|
      next f (k.mono up) b (t0.trans up) (fibre.mono a (by simp)) (fun u i n => (old u i n).mono a (by simp)) len sub.2
        (rest _ _ (prod sub.2).1 (by grw [(prod sub.2).2, ← long, nsmul_le_nsmul_left (by simp) len]) kill) new.2 (by rw [← card]; linarith)
    obtain rfl | e := eq_or_ne u s
    exacts [first, (old u i (by simpa [e] using n)).mono (by simp) b]

theorem Near.sliced {P Q : E.Sub} {M} (h : H.Near P A ε) (k : H.Near Q B ε) (le : Q.obj ≤ P.obj) (small : 0 + e ≤ m) (kills : E.Kills 0 (R.ϖ ^ M))
    (d1 : δ + T.card * (r * δ) ≤ 1) : ∃ A' B' : _ → E.L.Sub Unit, Sliced T r A' B' ∧
      ∀ a ≤ D, |rk (A' a) - rk (A a)| ≤ 4 ^ (∑ k, D k) * ε ∧ |rk (B' a) - rk (B a)| ≤ 4 ^ (∑ k, D k) * ε := by
  have z : 0 ≤ D := by simp
  have near {P : E.Sub} {A F G a} (h : H.Near P A ε) (f : H.IsHull m 0 0 G F) (p : G ≤ P.obj 0) (q : exc (A 0) G ≤ ε) (l : a ≤ D) :
      |rk (F a) - rk (A a)| ≤ 4 ^ (∑ k, D k) * ε := by
    obtain ⟨X, x, hi, b⟩ := h.high
    have st : Stable P.obj := fun _ _ _ ⟨_, e, s⟩ l => image_le_iff.2 fun _ m => mem_preimage.2 (P.act_mem e l s m)
    have := f.bound (by simpa using hi) ((st.gen_le w p).trans x)
    rw [abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
    exact ⟨by grw [rk_le_rk_add_excess _ (A a), f.good.excess_le_four_pow_mul h.good w l, this, b], by grw [rk_le_rk_add_excess _ (F a), h.good.excess_le_four_pow_mul f.good z l, ← f.le, q]⟩
  obtain ⟨X, x, lx, ex⟩ := h.low
  obtain ⟨Y, y, ly, ey⟩ := k.low
  have hom (n) : R.Hom 0 0 (R.ϖ ^ n) := ⟨0, rfl, R.pow_mem n⟩
  have one : R.Hom 0 0 R.ϖ := ⟨0, rfl, R.ϖ_mem⟩
  choose F f using fun n => exists_hull sp l w (a := 0) small d0 le_rfl (by linarith [show 0 ≤ T.card * (r * δ) by positivity])
    ((lx.times_bot (hom n) lx.le).sup_bot ly)
  have succ (n) : times E 0 0 R.ϖ (times E 0 0 (R.ϖ ^ n) X) = times E 0 0 (R.ϖ ^ (n + 1)) X := by rw [one.times_times (hom n) z lx.left, pow_succ']
  have md : m + 0 ≤ d := le_self_add.trans l
  refine ⟨F 0, F M, ?_, fun a p => ⟨near h (f 0) ?_ ?_ p, near k (f M) (sup_le ?_ y) (by grw [← le_sup_right, ey]) p⟩⟩
  · clear kills
    induction M with
    | zero => exact .of_eq fun _ _ => rfl
    | succ n ih =>
      refine ih.trans ((f n).sliced sp l w d0 mem long (U := T) (f (n + 1)).toNice (fun a p => ?_) (by simpa) (by simpa) ?_ (by tauto))
      · refine (times_one p (H.le_top (f _).good a)).ge.trans ((f (n + 1)).maps (f n).good (f n).stable R.one_mem md (f n).sharp ?_ rfl p)
        refine (times_one z ((f _).le.trans (H.le_top (f _).good 0))).trans_le (sup_le ?_ (le_sup_right.trans (f n).le))
        exact succ n ▸ (image_mono _ (le_sup_left.trans (f n).le)).trans ((f n).stable one z)
      · exact (f n).maps (f _).good (f _).stable R.ϖ_mem md (f _).sharp <| (image_sup ..).trans_le <| sup_le
          ((succ n).trans_le (le_sup_left.trans (f _).le)) ((image_mono _ (le_sup_right.trans (f (n + 1)).le)).trans ((f _).stable one z))
  · rw [pow_zero, times_one z lx.left]; exact sup_le x (y.trans (le 0))
  · grw [pow_zero, times_one z lx.left, ← le_sup_left, ex]
  · exact image_le_iff.2 fun _ i => mem_preimage.2 ((H.bot_eq 0).trans_le bot_le (kills 0 z _ (lx.left i)))

end Heart

end SteinbergRankThree.Picard.Slices

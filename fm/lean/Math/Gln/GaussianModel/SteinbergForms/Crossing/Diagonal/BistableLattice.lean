import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Minimisers
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Generators
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.Operators

noncomputable section
namespace SteinbergForms.Crossing.Diagonal
open GaussianFoundations RankTwoForms ValuedField Finset

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ J : Type} [Finite ι] [Finite κ] {A B X Y Z lo hi : K.Mod ι} {t : ℝ}

abbrev out (t : ℝ) (X Y : K.Mod ι) : ℝ := len X (Y ⊔ twist t X)

theorem len_act_eq (f : K.Map ι κ) (X) {Y} (w : f.act X ≲ Y) : len (f.act X) Y = len X (f.submodulePreimage Y) := by
  have v : X ≲ f.submodulePreimage Y := (act_le_iff.1 le_rfl).trans_within (w.submodulePreimage_mono f)
  have k : sub f.ker ≤ f.submodulePreimage Y := by simpa using (preact_act f ⊥).ge.trans (preact_mono f (show f.act ⊥ ≤ Y by simp))
  rw [← sup_eq_left.2 k, ← len_act_act f X _]
  exact len_congr_right (by rw [← act_inf_preact]; exact le_antisymm (le_inf (by grw [inf_le_left]) (by grw [inf_le_right])) (by grw [act_inf_preact, act_le_iff.2 (le_refl (f.submodulePreimage Y))]))

set_option maxHeartbeats 400000 in
theorem exists_round (L R : Set (K.Map ι ι)) (comm : ∀ f ∈ L, ∀ g ∈ R, f * g = g * f) (w : hi ≲ lo) (a : A ∈ Set.Icc lo hi) (b : B ∈ Set.Icc lo hi)
    (l : ∀ f ∈ L, f.act A ≤ A ∧ f.act lo ≤ lo ∧ f.act hi ≤ hi) (r : ∀ g ∈ R, g.act B ≤ B) :
    ∃ X ∈ Set.Icc lo hi, (∀ f ∈ L ∪ R, f.act X ≤ X) ∧ ∀ t ≥ 0, out t X B ≤ 2 * out t A B ∧ out t B X ≤ 2 * out t B A := by
  let P := {X ∈ Set.Icc lo hi | ∀ g ∈ R, g.act X ≤ X}
  let c (X : K.Mod ι) := len X lo - 2 * len (X ⊓ A) lo
  have step {X Y} (x : X ∈ Set.Icc lo hi) (y : Y ∈ Set.Icc lo hi) (h : X ≤ Y) : c Y - c X = len Y X - 2 * len (Y ⊓ A) X := by
    simp only [c, len_eq_of_le_right Y x.1, len_eq_of_le_right (Y ⊓ A) x.1, inf_right_comm Y A, inf_eq_right.2 h]; ring
  have s : Submodular P c :=
    { nonempty := ⟨B, b, r⟩
      torsion := ⟨hi, lo, w, fun _ h => h.1⟩
      sup x y := ⟨⟨le_sup_of_le_left x.1.1, sup_le x.1.2 y.1.2⟩, fun g m => by grw [act_sup, x.2 g m, y.2 g m]⟩
      inf x y := ⟨⟨le_inf x.1.1 y.1.1, inf_le_of_left_le x.1.2⟩, fun g m => le_inf (by grw [inf_le_left, x.2 g m]) (by grw [inf_le_right, y.2 g m])⟩
      le_add {X Y} x y := by
        obtain ⟨x, -⟩ := x; obtain ⟨y, -⟩ := y
        have h := len_modular_left (le_inf x.1 a.1) (Y ⊓ A) (w.mono (sup_le (inf_le_of_right_le a.2) (inf_le_of_right_le a.2)) le_rfl)
        rw [← inf_inf_distrib_right] at h
        simp only [c]; linarith [len_modular_left x.1 Y (w.mono (sup_le x.2 y.2) le_rfl),
          len_mono_left (sup_le (inf_le_inf_right A le_sup_left) (inf_le_inf_right A le_sup_right) : X ⊓ A ⊔ Y ⊓ A ≤ (X ⊔ Y) ⊓ A) lo]
      closed _ := by
        refine ContinuousOn.preimage_isClosed_of_isClosed (f := c) ((continuousOn_len (by fun_prop) (by fun_prop) fun X x => by within [x.1]).sub
          ((continuousOn_len (by fun_prop) (by fun_prop) fun X x => by within [x.1]).const_mul _)) (isClosed_Icc.and ?_) isClosed_Iic
        simp only [Set.ofPred_forall, act_eq_relImage]
        exact isClosed_biInter fun _ _ => isClosed_le (by fun_prop) (by fun_prop)
      bounded := ⟨-2 * len A lo, fun X _ => by simp only [c]; linarith [len_nonneg X lo, len_mono_left (inf_le_right : X ⊓ A ≤ A) lo]⟩ }
  obtain ⟨X, m, least⟩ : ∃ X, IsLeast _ X := ⟨_, s.isLeast⟩
  obtain ⟨x, st⟩ := m.mem
  have down {Y} (l : lo ≤ Y) (h : ∀ g ∈ R, g.act Y ≤ Y) : X ⊓ Y ∈ P ∧ c X - c (X ⊓ Y) = len X Y - 2 * len (X ⊓ A) Y :=
    have y : X ⊓ Y ∈ Set.Icc lo hi := ⟨le_inf x.1 l, inf_le_of_left_le x.2⟩
    ⟨⟨y, fun g m => le_inf (by grw [inf_le_left, st g m]) (by grw [inf_le_right, h g m])⟩, by
      rw [step y x inf_le_left, inf_comm X Y, len_inf', len_inf_of_le inf_le_left]⟩
  have up {Y} (l : Y ≤ hi) (h : ∀ g ∈ R, g.act Y ≤ Y) : 2 * len ((X ⊔ Y) ⊓ A) X ≤ len Y X := by
    have y : X ⊔ Y ∈ Set.Icc lo hi := ⟨le_sup_of_le_left x.1, sup_le x.2 l⟩
    linarith [step x y le_sup_left, m.le ⟨y, fun g m => by grw [act_sup, st g m, h g m]⟩, len_sup' Y X]
  refine ⟨X, x, fun f h => h.elim (fun h => ?_) (st f), fun t p => ⟨?_, ?_⟩⟩
  · obtain ⟨fa, fl, fh⟩ := l f h
    obtain ⟨y, e⟩ := down (Y := f.submodulePreimage X) (act_le_iff.1 (fl.trans x.1)) fun g m => act_le_iff.1 (by
      grw [← act_mul, comm f h g m, act_mul, act_le_iff.2 (le_refl (f.submodulePreimage X)), st g m])
    have fx : f.act X ≤ hi := by grw [x.2, fh]
    have u := up fx fun g m => by grw [← act_mul, ← comm f h g m, act_mul, st g m]
    have k : f.act (X ⊓ A) ≤ (X ⊔ f.act X) ⊓ A := le_inf (by grw [inf_le_left, ← le_sup_right]) (by grw [inf_le_right, fa])
    rw [← len_act_eq f X (w.mono fx x.1), ← len_act_eq f (X ⊓ A) (w.mono ((act_mono f inf_le_left).trans fx) x.1)] at e
    exact act_le_iff.2 ((least (m.of_le y (by linarith [len_mono_left k X (w.mono (inf_le_of_right_le a.2) x.1)]))).trans inf_le_right)
  · obtain ⟨y, e⟩ := down (Y := B ⊔ twist t X) (le_sup_of_le_left b.1) fun g m => by grw [act_sup, act_twist, r g m, st g m]
    have : len (X ⊓ A) (B ⊔ twist t X) ≤ out t (X ⊓ A) B := len_mono_right _ (by grw [inf_le_left]) (w.mono (inf_le_of_right_le a.2) (le_sup_of_le_left b.1))
    have k := len_sup_twist_mono (inf_le_right : X ⊓ A ≤ A) (le_refl B) p (w.mono a.2 (le_sup_of_le_left b.1))
    linarith only [m.le y, e, this, k]
  have top {Y} : B ⊓ Y ≤ hi := inf_le_of_left_le b.2
  have u := up (Y := B ⊓ twist (-t) X) top fun g m => le_inf (by grw [inf_le_left, r g m]) (by grw [inf_le_right, act_twist, st g m])
  have e := len_split A (le_sup_left : X ≤ X ⊔ B ⊓ twist (-t) X) (w.mono (sup_le x.2 top) x.1)
  rw [len_sup', sup_comm X (B ⊓ _), len_sup_of_le (le_sup_left : X ≤ X ⊔ A), sup_comm _ X] at e
  have bot : lo ≤ X ⊔ A := le_sup_of_le_left x.1
  have : len (B ⊓ twist (-t) X) (X ⊔ A) ≤ len (B ⊓ twist (-t) (X ⊔ A)) (X ⊔ A) := len_mono_left (by gcongr; exact le_sup_left) _ (w.mono top bot)
  linarith only [u, e, this, len_sup_twist_eq_ker B X p (w.mono b.2 x.1), len_sup_twist_eq_ker B (X ⊔ A) p (w.mono b.2 bot),
    len_sup_twist_mono (le_refl B) (le_sup_right : A ≤ X ⊔ A) p (w.mono b.2 (le_sup_of_le_left a.1))]

def Keeps (L : J → J → Set (K.Map ι ι)) (X : J → K.Mod ι) : Prop := ∀ ⦃a b f⦄, f ∈ L a b → f.act (X a) ≤ X b

open Classical in
def block [Finite J] (p : J → Prop) (σ : J → J) (f : K.Map ι ι) : K.Map (J × ι) (J × ι) :=
  (Lin.Map.pi fun d => if p d then f else 0).comp (.ofMat (.pull (Prod.map σ id)))

open Classical in
theorem block_apply [Finite J] (p : J → Prop) (σ) (f : K.Map ι ι) (x d) :
    (fun i => sub.onMap (block p σ f) x (d, i)) = if p d then sub.onMap f fun i => x (σ d, i) else 0 := by
  split <;> simp [block, Function.comp_def, *] <;> rfl

set_option maxHeartbeats 400000 in
theorem exists_bistable [Fintype J] {L R : J → J → Set (K.Map ι ι)} {lo hi A B : J × J → K.Mod ι} (comm : ∀ {a a' b b'}, ∀ f ∈ L a a', ∀ g ∈ R b b', f * g = g * f)
    (w : ∀ d, hi d ≲ lo d) (a : A ∈ Set.Icc lo hi) (b : B ∈ Set.Icc lo hi) (l : ∀ X ∈ [A, lo, hi], ∀ b, Keeps L fun a => X (a, b)) (r : ∀ a, Keeps R fun b => B (a, b)) :
    ∃ X ∈ Set.Icc lo hi, (∀ b, Keeps L fun a => X (a, b)) ∧ (∀ a, Keeps R fun b => X (a, b)) ∧
      ∀ t ≥ 0, ∀ d, out t (X d) (B d) ≤ 2 * ∑ d, out t (A d) (B d) ∧ out t (B d) (X d) ≤ 2 * ∑ d, out t (B d) (A d) := by
  classical
  have keep {X : J × J → K.Mod ι} {p σ} {f : K.Map ι ι} (h : ∀ d, p d → f.act (X (σ d)) ≤ X d) : (block p σ f).act (.pi X) ≤ .pi X :=
    act_le_iff.2 fun x m => (mem_preact _).2 <| Lin.Sub.mem_pi.2 fun d => by
      rw [block_apply]; split; exacts [h d ‹_› ((mem_act _).2 ⟨_, Lin.Sub.mem_pi.1 m _, rfl⟩), zero_mem _]
  have mono {X Y : J × J → K.Mod ι} (h : X ≤ Y) : Lin.Sub.pi X ≤ .pi Y := fun x m => Lin.Sub.mem_pi.2 fun d => h d (Lin.Sub.mem_pi.1 m d)
  have v := Within.pi w
  obtain ⟨X, x, st, near⟩ := exists_round {F | ∃ a a', ∃ f ∈ L a a', block (·.1 = a') (fun d : J × J => (a, d.2)) f = F}
    {F | ∃ b b', ∃ g ∈ R b b', block (·.2 = b') (fun d : J × J => (d.1, b)) g = F} (by
      rintro _ ⟨a, a', f, m, rfl⟩ _ ⟨b, b', g, k, rfl⟩
      ext x ⟨d, i⟩
      by_cases p : d.1 = a' <;> by_cases q : d.2 = b' <;> simp [block, Function.comp_def, p, q, ← Pi.zero_def]
      exact congr($(comm f m g k) _ i)) v ⟨mono a.1, mono a.2⟩ ⟨mono b.1, mono b.2⟩
    (by rintro _ ⟨a, a', f, m, rfl⟩; and_intros <;> exact keep fun d e => l _ (by simp) _ (e ▸ m))
    (by rintro _ ⟨a, a', f, m, rfl⟩; exact keep fun d e => r _ (e ▸ m))
  let π (d : J × J) (X : K.Mod ((J × J) × ι)) := X.map (.pull (d, ·))
  have e (Y d) : π d (.pi Y) = Y d := le_antisymm (by rintro _ k; obtain ⟨x, m, rfl⟩ := Lin.Sub.mem_map.1 k; simpa [Function.comp_def] using Lin.Sub.mem_pi.1 m d)
    fun y m => Lin.Sub.mem_map.2 ⟨fun p => if p.1 = d then y p.2 else 0, Lin.Sub.mem_pi.2 fun c => by by_cases h : c = d <;> simp [h, m, ← Pi.zero_def], by simp [Function.comp_def]⟩
  have part {p σ d} {f : K.Map ι ι} (h : (block p σ f).act X ≤ X) (k : p d) : f.act (π (σ d) X) ≤ π d X := act_le_iff.2 fun _ z => by
    obtain ⟨x, m, rfl⟩ := Lin.Sub.mem_map.1 z
    exact (mem_preact _).2 (Lin.Sub.mem_map.2 ⟨_, h ((mem_act _).2 ⟨x, m, rfl⟩), by simpa [Function.comp_def, k] using block_apply p σ f x d⟩)
  have le {t} (d) {Y Z} (w : Y ≲ Z) : out t (π d Y) (π d Z) ≤ out t Y Z := by simpa [π, out, Lin.Sub.map_sup] using len_map_le (.pull (d, ·)) Y (Z ⊔ twist t Y)
  have sum (t) {Y Z : J × J → K.Mod ι} (w : ∀ d, Y d ≲ Z d) : out t (.pi Y) (.pi Z) = ∑ d, out t (Y d) (Z d) := by
    simpa [out, Lin.Sub.pi_sup] using len_pi Y (fun d => Z d ⊔ twist t (Y d)) fun d => (w d).trans_le le_sup_left
  refine ⟨(π · X), ⟨fun d => (e lo d).ge.trans (by simp only [π]; grw [x.1]), fun d => (e hi d).le.trans' (by simp only [π]; grw [x.2])⟩,
    fun b a a' f m => @part (·.1 = a') (fun d => (a, d.2)) (a', b) f (st _ (.inl ⟨a, a', f, m, rfl⟩)) rfl, fun a b b' f m =>
    @part (·.2 = b') (fun d => (d.1, b)) (a, b') f (st _ (.inr ⟨b, b', f, m, rfl⟩)) rfl, fun t p d => ?_⟩
  rw [← sum t (Y := A) (Z := B) fun d => (w d).mono (a.2 d) (b.1 d), ← sum t (Y := B) (Z := A) fun d => (w d).mono (b.2 d) (a.1 d), ← e B d]
  exact ⟨(le d (v.mono x.2 (mono b.1))).trans (near t p).1, (le d (v.mono (mono b.2) x.1)).trans (near t p).2⟩

end SteinbergForms.Crossing.Diagonal

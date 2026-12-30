import Gln.GaussianModel.MaassForms.Reduction.ValuationRanks.PoleRanks
import Gln.GaussianModel.MaassForms.RichFields.RichSubfields

namespace Maass.Reduction.ValuationRanks.Valuations
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Function
noncomputable section

theorem group_inj {L : Lin} {ι : Type} {X Y : L.Sub ι} (e : X.group = Y.group) : X = Y := by cases X; cases Y; congr

structure Category (F : Lin) [Tensor F] where
  Has {ι κ : Type} [Finite ι] [Finite κ] : F.Map ι κ → Prop
  rank {ι κ : Type} [Finite ι] [Finite κ] : F.Map ι κ → ℝ
  ofMat {ι κ : Type} [Finite ι] [Finite κ] (m : Mat ι κ) : Has (.ofMat m)
  add {ι κ : Type} [Finite ι] [Finite κ] {a b : F.Map ι κ} : Has a → Has b → Has (a + b)
  comp {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {a : F.Map ι κ} {b : F.Map κ μ} : Has b → Has a → Has (b.comp a)
  copy {ι κ : Type} [Finite ι] [Finite κ] {a : F.Map ι κ} (g) : Has a → Has ((perm g).onMap a)
  nonneg {ι κ : Type} [Finite ι] [Finite κ] (a : F.Map ι κ) : 0 ≤ rank a
  rank_add {ι κ : Type} [Finite ι] [Finite κ] (a b : F.Map ι κ) : rank (a + b) ≤ rank a + rank b
  rank_left {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {a : F.Map ι κ} {b : F.Map κ μ} : Has b → rank (b.comp a) ≤ rank a
  rank_right {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {a : F.Map ι κ} {b : F.Map κ μ} : Has a → rank (b.comp a) ≤ rank b
  rank_copy {ι κ : Type} [Finite ι] [Finite κ] (a : F.Map ι κ) (g) : rank ((perm g).onMap a) = rank a
  rank_proj {ι : Type} [Finite ι] {e : F.Map ι ι} : Has e → (∀ u, e (e u) = e u) → rank e = rk e.range

namespace Category
variable {F : Lin} [Tensor F] (C : Category F)

structure Splits (P : Class F) : Prop where
  proj {ι : Type} [Finite ι] {A : F.Sub ι} : P A → ∃ e : F.Map ι ι, P.HasMap e ∧ C.Has e ∧ (∀ u, e u ∈ A) ∧ ∀ u ∈ A, e u = u
  split {ι κ : Type} [Finite ι] [Finite κ] {a : F.Map ι κ} : P.HasMap a → C.Has a →
    ∃ c : F.Map κ ι, P.HasMap c ∧ C.Has c ∧ (∀ w, c (a (c w)) = c w) ∧ C.rank (a - a.comp (c.comp a)) ≤ 0

variable {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {a a' : F.Map ι κ} {b : F.Map κ μ} {P : Class F} {A A' : F.Sub ι} {B : F.Sub κ}

theorem one : C.Has (1 : F.Map ι ι) := by simpa using C.ofMat (1 : Mat ι ι)
theorem zero : C.Has (0 : F.Map ι κ) := by simpa using C.ofMat (0 : Mat ι κ)
theorem rank_zero : C.rank (0 : F.Map ι κ) ≤ 0 := 
  (C.rank_left (a := (0 : F.Map ι ι)) C.zero).trans (by rw [C.rank_proj C.zero] <;> simp)

variable (ι κ) in
def maps : AddSubgroup (F.Map ι κ) where
  carrier := {a | C.Has a}
  zero_mem' := C.zero
  add_mem' := C.add
  neg_mem' h := (congrArg C.Has (by ext; simp)).mp (C.comp (C.ofMat (-1)) h)

theorem sub (h : C.Has a) (h' : C.Has a') : C.Has (a - a') := (C.maps ι κ).sub_mem h h'
theorem pair {b : F.Map ι μ} (h : C.Has a) (h' : C.Has b) : C.Has (a.pair b) := by
  convert C.add (C.comp (C.ofMat .inl) h) (C.comp (C.ofMat .inr) h'); ext _ (_ | _) <;> simp

variable (ι κ) in
def null : AddSubgroup (F.Map ι κ) where
  carrier := {a | C.rank a ≤ 0}
  zero_mem' := C.rank_zero
  add_mem' h h' := (C.rank_add ..).trans (add_nonpos h h')
  neg_mem' h := le_of_eq_of_le (congrArg C.rank (by ext; simp)) ((C.rank_left (C.ofMat (-1))).trans h)

structure Vectors where
  M : Type
  [group : AddCommGroup M]
  act {ι κ : Type} [Finite ι] [Finite κ] : F.Map ι κ → (ι → M) →+ κ → M
  ofMat {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (m) : act (.ofMat f) m = f.app m
  sub {ι κ : Type} [Finite ι] [Finite κ] {a b : F.Map ι κ} : C.Has a → C.Has b → ∀ m, act (a - b) m = act a m - act b m
  comp {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {a : F.Map ι κ} {b : F.Map κ μ} : C.Has b → C.Has a → ∀ m, act (b.comp a) m = act b (act a m)
  null {ι κ : Type} [Finite ι] [Finite κ] {a : F.Map ι κ} : C.Has a → (C.rank a ≤ 0 ↔ ∀ m, act a m = 0)

attribute [instance] Vectors.group

theorem nonempty_vectors : Nonempty C.Vectors := by
  classical
  let π {ι : Type} [Finite ι] (i : ι) : F.Map ι Unit := .ofMat (.pull fun _ => i)
  let s {ι : Type} [Finite ι] (i : ι) : F.Map Unit ι := .ofMat (.of fun x j => if j = i then x () else 0)
  have sum {ι : Type} [Fintype ι] (u) : ∑ i : ι, s i (π i u) = u := by ext; simp [s, π]
  let N := (C.null Unit Unit).comap (C.maps Unit Unit).subtype
  let mul {ι κ : Type} [Finite ι] [Finite κ] {a : F.Map ι κ} (h : C.Has a) : C.maps Unit ι →+ C.maps Unit κ :=
    .mk' (fun x => ⟨a.comp x, C.comp h x.2⟩) fun _ _ => Subtype.ext (Lin.Map.comp_add ..)
  let cls (ι : Type) [Finite ι] : C.maps Unit ι →+ ι → _ ⧸ N := .pi fun i => (QuotientAddGroup.mk' N).comp (mul (a := π i) (C.ofMat _))
  have zero {ι : Type} [Finite ι] (x) : cls ι x = 0 ↔ C.rank x.1 ≤ 0 := by
    have := Fintype.ofFinite ι
    refine (funext_iff.trans (forall_congr' fun _ => QuotientAddGroup.eq_zero_iff _)).trans ⟨fun h => ?_, fun h _ => (C.rank_left (C.ofMat _)).trans h⟩
    rw [show x.1 = ∑ i, (s i).comp ((π i).comp x.1) by ext1; simp [sum]]
    exact (C.null ..).sum_mem fun i _ => (C.rank_left (C.ofMat _)).trans (h i)
  have onto (ι : Type) [Finite ι] : Surjective (cls ι) := fun m => by
    have := Fintype.ofFinite ι
    refine ⟨∑ i, mul (a := s i) (C.ofMat _) (m i).out, funext fun i => .trans (congrArg QuotientAddGroup.mk ?_) (QuotientAddGroup.out_eq' (m i))⟩
    ext; simp [mul, s, π]
  have {ι κ : Type} [Finite ι] [Finite κ] (a : F.Map ι κ) : ∃ f : _ →+ _, ∀ (h : C.Has a) x, f (cls ι x) = cls κ (mul h x) := by
    by_cases h : C.Has a
    · exact ⟨(cls ι).liftOfSurjective (onto ι) ⟨(cls κ).comp (mul h), fun x m => (zero _).2 ((C.rank_left h).trans ((zero x).1 m))⟩, by simp⟩
    · exact ⟨0, by simp [h]⟩
  choose act e using @this
  refine ⟨{ M := _ ⧸ N, act, ofMat := ?_, sub := ?_, comp := ?_, null := ?_ }⟩ <;> intro ι
  · refine fun f => (onto ι).forall.2 fun x => (e _ (C.ofMat f) x).trans (funext fun k => ?_)
    refine .trans (congrArg (QuotientAddGroup.mk' N) ?_) (f.app_natural (QuotientAddGroup.mk' N) (fun i => mul (a := π i) (C.ofMat _) x) k).symm
    ext u; refine .trans ?_ (f.app_natural (.mk' (fun y : C.maps Unit Unit => y.1 u ()) fun _ _ => rfl) _ k)
    change _ = f.app (fun i => π i (x.1 u) ()) k; simp [mul, π]
  · exact fun h h' => (onto ι).forall.2 fun x => by rw [e _ h, e _ h', e _ (C.sub h h'), ← map_sub]; rfl
  · exact fun h h' => (onto ι).forall.2 fun x => by rw [e _ h', e _ h, e _ (C.comp h h')]; rfl
  · intro κ _ _ a h; have := Fintype.ofFinite ι
    simp only [(onto ι).forall, e _ h, zero]
    refine ⟨fun z x => (C.rank_right x.2).trans z, fun z => ?_⟩
    rw [show a = ∑ i, (a.comp (s i)).comp (π i) by ext1; simp [← map_sum, sum]]
    exact (C.null ..).sum_mem fun i _ => (C.rank_right (C.ofMat _)).trans (z ⟨s i, C.ofMat _⟩)

namespace Vectors
variable {C} (V : C.Vectors)

@[simp] theorem one (m) : V.act (1 : F.Map ι ι) m = m := by simpa using V.ofMat (1 : Mat ι ι) m
@[simp] theorem zero (m) : V.act (0 : F.Map ι κ) m = 0 := by rw [← Lin.Map.ofMat_zero, V.ofMat]; simp

def value (A : F.Sub ι) : AddSubgroup (ι → V.M) := ⨅ (a : F.Map ι ι) (_ : C.Has a) (_ : ∀ u ∈ A, a u = 0), (V.act a).ker

theorem act_mem (h : C.Has a) (l : ∀ u, a u ∈ B) (m) : V.act a m ∈ V.value B := by
  simp only [value, AddSubgroup.mem_iInf, AddMonoidHom.mem_ker]
  intro b k z; rw [← V.comp k h, show b.comp a = 0 from Lin.Map.ext fun _ => z _ (l _), zero]

theorem mem_value {e : F.Map ι ι} (h : C.Has e ∧ (∀ u, e u ∈ A) ∧ ∀ u ∈ A, e u = u) {m} : m ∈ V.value A ↔ V.act e m = m := by
  refine ⟨fun k => ?_, fun k => k ▸ V.act_mem h.1 h.2.1 m⟩
  simp only [value, AddSubgroup.mem_iInf] at k
  simpa [V.sub h.1 C.one, sub_eq_zero] using k _ (C.sub h.1 C.one) (by simp +contextual [h.2.2])

theorem map_value {e : F.Map ι ι} (h : C.Has e ∧ (∀ u, e u ∈ A) ∧ ∀ u ∈ A, e u = u) (k : C.Has a) :
    (V.value A).map (V.act a) = (V.act (a.comp e)).range := by
  ext; simp only [AddSubgroup.mem_map, AddMonoidHom.mem_range, V.comp k h.1]
  exact ⟨fun ⟨m, x, y⟩ => ⟨m, by rwa [(V.mem_value h).1 x]⟩, fun ⟨m, x⟩ => ⟨_, V.act_mem h.1 h.2.1 m, x⟩⟩

theorem le_comap_iff {e : F.Map ι ι} {d : F.Map κ κ} (h : C.Has e ∧ (∀ u, e u ∈ A) ∧ ∀ u ∈ A, e u = u)
    (h' : C.Has d ∧ (∀ u, d u ∈ B) ∧ ∀ u ∈ B, d u = u) (k : C.Has a) : V.value A ≤ (V.value B).comap (V.act a) ↔ C.rank ((d - 1).comp (a.comp e)) ≤ 0 := by
  rw [← AddSubgroup.map_le_iff_le_comap, V.map_value h k, V.null (C.comp (C.sub h'.1 C.one) (C.comp k h.1))]
  simp [SetLike.le_def, V.mem_value h', V.comp (C.sub h'.1 C.one) (C.comp k h.1), V.sub h'.1 C.one, sub_eq_zero]

@[simp] theorem value_top : V.value (⊤ : F.Sub ι) = ⊤ := by ext; rw [V.mem_value ⟨C.one, by simp⟩]; simp
theorem value_bot : V.value (⊥ : F.Sub ι) = ⊥ := by ext; rw [V.mem_value ⟨C.zero, by simp⟩]; simp [eq_comm]
theorem act_ofMat (f : Mat ι κ) : V.act (.ofMat f) = f.app := AddMonoidHom.ext (V.ofMat f)

theorem exists_exact (s : C.Splits P) (m : P.HasMap a) (h : C.Has a) (n : P A) :
    ∃ K B, P K ∧ P B ∧ V.value K = V.value A ⊓ (V.act a).ker ∧ V.value B = (V.value A).map (V.act a) ∧ rk K + rk B = rk A ∧ (A = ⊤ → rk B = C.rank a) := by
  obtain ⟨e, me, p⟩ := s.proj n
  have hb := C.comp h p.1; obtain ⟨c, mc, hc, inv, z⟩ := s.split (m.comp me) hb
  have q := C.comp hb hc
  have k (m) : V.act a (V.act e (V.act c (V.act a (V.act e m)))) = V.act a (V.act e m) := by
    have := (V.null (C.sub hb (C.comp hb (C.comp hc hb)))).1 z m
    rwa [V.sub hb (C.comp hb (C.comp hc hb)), V.comp hb (C.comp hc hb), V.comp hc hb, V.comp h p.1, V.comp h p.1, sub_eq_zero, eq_comm] at this
  simp only [Lin.Map.comp_apply] at inv
  have r := C.sub C.one (C.comp hc hb)
  refine ⟨A ⊓ (((a.comp e).comp c).comp a).ker, ((a.comp e).comp c).range, P.inf n ((((m.comp me).comp mc).comp m).preimage P.bot),
    ((m.comp me).comp mc).image P.top, ?_, ?_, ?_, ?_⟩
  · ext x
    rw [V.mem_value ⟨C.comp p.1 r, fun u => mem_inf.2 ⟨p.2.1 _, by simp [inv]⟩, fun u m => by
      have : c (a u) = 0 := by simpa [inv] using congrArg c (mem_bot.1 (Lin.Map.mem_preimage.1 m.2))
      simp [p.2.2 u m.1, this]⟩]
    simp only [V.comp p.1 r, V.sub C.one (C.comp hc hb), V.comp hc hb, V.comp h p.1, one, AddSubgroup.mem_inf, AddMonoidHom.mem_ker]
    exact ⟨fun x => x ▸ ⟨V.act_mem p.1 p.2.1 _, by simp [k]⟩, fun x => by simp [(V.mem_value p).1 x.1, x.2]⟩
  · ext x
    rw [V.map_value p h, V.mem_value ⟨q, fun u => Lin.Map.mem_image.2 ⟨u, mem_top, rfl⟩, by simp [inv]⟩, V.comp hb hc]
    exact ⟨fun x => ⟨_, x⟩, by rintro ⟨x, rfl⟩; simp [V.comp h p.1, k]⟩
  · convert (((a.comp e).comp c).comp a).rk_exact A using 3
    ext; simp only [Lin.Map.mem_image]
    exact ⟨fun ⟨w, _, x⟩ => ⟨e (c w), p.2.1 _, by simpa [inv] using x⟩, fun ⟨u, _, x⟩ => ⟨a u, mem_top, x⟩⟩
  · rintro rfl; obtain rfl : e = 1 := Lin.Map.ext fun u => p.2.2 u mem_top
    rw [← C.rank_proj q fun w => congrArg a (inv w)]
    exact (C.rank_right hc).antisymm (by simpa [Lin.Map.comp_assoc] using (C.rank_add ..).trans (add_le_add z (C.rank_right (b := a.comp c) h)))

theorem exists_comap (s : C.Splits P) (f : Mat ι κ) (m : P A) (n : P B) : ∃ K, P K ∧ V.value K = V.value A ⊓ (V.value B).comap f.app := by
  obtain ⟨e, me, p⟩ := s.proj n
  obtain ⟨K, _, k, -, h, -⟩ := V.exists_exact s ((me.sub .one).comp (.ofMat f)) (C.comp (C.sub p.1 C.one) (C.ofMat f)) m
  exact ⟨K, k, by ext; simp [h, V.mem_value p, V.comp (C.sub p.1 C.one) (C.ofMat f), V.sub p.1 C.one, V.ofMat, sub_eq_zero]⟩

theorem exists_map (s : C.Splits P) (f : Mat ι κ) (m : P A) : ∃ B, P B ∧ V.value B = (V.value A).map f.app :=
  let ⟨_, B, _, k, _, h, _⟩ := V.exists_exact s (.ofMat f) (C.ofMat f) m; ⟨B, k, V.act_ofMat f ▸ h⟩

theorem exists_inf (s : C.Splits P) (m : P A) (n : P A') : ∃ K, P K ∧ V.value K = V.value A ⊓ V.value A' :=
  (V.exists_comap s 1 m n).imp fun _ h => ⟨h.1, by ext; simp [h.2]⟩

variable (s : C.Splits ⊤)
include s

theorem rk_le (l : V.value A ≤ V.value A') : rk A ≤ rk A' := by
  obtain ⟨e, -, p⟩ := s.proj (A := A) trivial; obtain ⟨d, -, q⟩ := s.proj (A := A') trivial
  have r {A} {e : F.Map ι ι} (h : C.Has e ∧ (∀ u, e u ∈ A) ∧ ∀ u ∈ A, e u = u) : C.rank e = rk (A : F.Sub ι) :=
    (C.rank_proj h.1 fun _ => h.2.2 _ (h.2.1 _)).trans (congrArg _ (by ext; simp; grind))
  have := (C.rank_add ..).trans (add_le_add (C.rank_right (b := d) p.1) ((C.null ..).neg_mem ((V.le_comap_iff p q C.one).1 fun _ m => by simpa using l m)))
  simpa [Lin.Map.sub_comp, r p, r q] using this

def lin : Lin where
  M := V.M
  IsSub {ι} X := ∃ (_ : Finite ι) (A : F.Sub ι), V.value A = X
  top := ⟨‹_›, ⊤, V.value_top⟩
  inf := by rintro _ _ _ _ ⟨_, A, rfl⟩ ⟨_, B, rfl⟩; exact ⟨‹_›, (V.exists_inf s trivial trivial).imp fun _ => And.right⟩
  map := by rintro _ _ _ _ f _ ⟨_, A, rfl⟩; exact ⟨‹_›, (V.exists_map s f trivial).imp fun _ => And.right⟩
  comap := by rintro _ _ _ _ f _ ⟨_, A, rfl⟩; exact ⟨‹_›, by simpa using V.exists_comap s f (A := ⊤) (B := A) trivial trivial⟩

def lax : Lax F (V.lin s) where
  toFun A := ⟨V.value A, ‹_›, A, rfl⟩
  map_top := group_inj V.value_top
  map_bot := group_inj V.value_bot
  le_comap {_ _ _ _ f A B} l := by
    obtain ⟨e, -, p⟩ := s.proj (A := A) trivial; obtain ⟨d, -, q⟩ := s.proj (A := B) trivial
    have := (V.le_comap_iff p q (C.ofMat f)).2 (le_of_eq_of_le (congrArg _ (by ext1; simp [q.2.2 _ (l (p.2.1 _))])) C.rank_zero)
    rwa [act_ofMat] at this

def lift (X : (V.lin s).Sub ι) : F.Sub ι := X.isSub.choose_spec.choose
@[simp] theorem lax_lift (X : (V.lin s).Sub ι) : V.lax s (V.lift s X) = X := group_inj X.isSub.choose_spec.choose_spec
theorem onto (X : (V.lin s).Sub ι) : ∃ A, V.lax s A = X := ⟨_, V.lax_lift s X⟩

theorem rk_lift {X : (V.lin s).Sub ι} (e : V.value A = X.group) : rk (V.lift s X) = rk A :=
  have := X.isSub.choose_spec.choose_spec.trans e.symm; (V.rk_le s this.le).antisymm (V.rk_le s this.ge)

instance : Ranked (V.lin s) where
  rank X := Ranked.rank X.isSub.choose_spec.choose
  rank_top := (V.rk_lift s (X := ⊤) V.value_top).trans (by simp)
  rank_exact f X := by
    obtain ⟨A, rfl⟩ := V.onto s X
    obtain ⟨K, B, -, -, k, b, e, -⟩ := V.exists_exact s (A := A) trivial (C.ofMat f) trivial
    rw [act_ofMat] at k b
    rwa [← V.rk_lift s (X := V.lax s A ⊓ ker f) k, ← V.rk_lift s (X := (V.lax s A).map f) b, ← V.rk_lift s (A := A) (X := V.lax s A) rfl] at e
  rank_strictMono {ι} _ X Y l := by
    obtain ⟨A, rfl⟩ := V.onto s X; obtain ⟨A', rfl⟩ := V.onto s Y; obtain ⟨e, -, p⟩ := s.proj (A := A) trivial
    obtain ⟨K, B, -, -, k, b, r, -⟩ := V.exists_exact s (A := A') trivial (C.sub p.1 C.one) trivial
    have ker : (V.act (e - 1)).ker = V.value A := by ext; simp [V.mem_value p, V.sub p.1 C.one, sub_eq_zero]
    refine (V.rk_lift s rfl).trans_lt (lt_of_lt_of_eq (lt_of_not_ge fun h => l.not_ge ?_) (V.rk_lift s (X := V.lax s A') rfl).symm)
    obtain rfl : B = ⊥ := rk_eq_zero.1 (by linarith [rk_nonneg B, V.rk_le s (A := A) ((le_inf (by exact l.le) ker.ge).trans k.ge)])
    rwa [value_bot, eq_comm, AddSubgroup.map_eq_bot_iff, ker] at b

@[simp] theorem rk_lax (A : F.Sub ι) : rk (V.lax s A) = rk A := V.rk_lift s rfl

theorem perm_le {f : Mat ι κ} (g) (l : V.lax s A ≤ (V.lax s B).comap f) : V.lax s (perm g A) ≤ (V.lax s (perm g B)).comap f := by
  have k {ι : Type} [Finite ι] {A : F.Sub ι} {e : F.Map ι ι} (h : C.Has e ∧ (∀ u, e u ∈ A) ∧ ∀ u ∈ A, e u = u) :
      C.Has ((perm g).onMap e) ∧ (∀ u, (perm g).onMap e u ∈ perm g A) ∧ ∀ u ∈ perm g A, (perm g).onMap e u = u :=
    ⟨C.copy g h.1, by simpa [SetLike.le_def] using (perm g).mono (X := ⊤) (Y := e.preimage A) fun _ => by simp [h],
      by simpa [SetLike.le_def, sub_eq_zero] using (perm g).mono (X := A) (Y := (e - 1).ker) fun _ m => by simp [h.2.2 _ m]⟩
  obtain ⟨e, -, p⟩ := s.proj (A := A) trivial; obtain ⟨d, -, q⟩ := s.proj (A := B) trivial
  have x := V.le_comap_iff p q (C.ofMat f); have y := V.le_comap_iff (k p) (k q) (C.ofMat f)
  rw [act_ofMat] at x y; rw [← C.rank_copy _ g] at x
  exact y.2 (by simpa using x.1 l)

theorem perm_lift (g) (A : F.Sub ι) : V.lax s (perm g (V.lift s (V.lax s A))) = V.lax s (perm g A) := by
  apply le_antisymm <;> exact (V.perm_le s (f := 1) g (by simp)).trans (comap_one _).le

def move (g : Equiv.Perm Site) : Lax (V.lin s) (V.lin s) where
  toFun X := V.lax s (perm g (V.lift s X))
  map_top {ι} _ := by simpa using V.perm_lift s (ι := ι) g ⊤
  map_bot {ι} _ := by simpa using V.perm_lift s (ι := ι) g ⊥
  le_comap l := V.perm_le s g (by simpa)

@[simp] theorem move_lax (g) (A : F.Sub ι) : V.move s g (V.lax s A) = V.lax s (perm g A) := V.perm_lift s g A
theorem move_one (X : (V.lin s).Sub ι) : V.move s 1 X = X := by obtain ⟨A, rfl⟩ := V.onto s X; simp
theorem move_mul (g h) (X : (V.lin s).Sub ι) : V.move s (g * h) X = V.move s g (V.move s h X) := by obtain ⟨A, rfl⟩ := V.onto s X; simp [perm_mul]

instance : Sited (V.lin s) where
  perm g := ⟨⟨V.move s g,
    fun f X => (Lax.map_le ..).antisymm' (by simpa [← move_mul, move_one] using (V.move s g).mono ((V.move s g⁻¹).map_le (V.move s g X) f)),
    fun f X => (Lax.comap_le ..).antisymm (by simpa [← move_mul, move_one] using (V.move s g).mono ((V.move s g⁻¹).comap_le (V.move s g X) f))⟩,
    fun X => by obtain ⟨A, rfl⟩ := V.onto s X; simp⟩
  perm_one := V.move_one s
  perm_mul := V.move_mul s
  exists_fixed X := (Sited.exists_fixed (V.lift s X)).imp fun _ h => ⟨h.1, fun g k => (congrArg (V.lax s ·) (h.2 g k)).trans (V.lax_lift s X)⟩

def point : Point F (V.lin s) := ⟨⟨V.lax s, V.rk_lax s⟩, fun g A => (V.move_lax s g A).symm⟩

theorem le_rk_tens {X : (V.lin s).Sub ι} {Y : (V.lin s).Sub κ} {S} (x : On S X) (y : On Sᶜ Y) : rk X * rk Y ≤ rk (X.tens Y) := by
  obtain ⟨T, l, c, x⟩ := x; obtain ⟨T', l', c', y⟩ := y; obtain ⟨A, rfl⟩ := V.onto s X; obtain ⟨B, rfl⟩ := V.onto s Y
  obtain ⟨g, U, f, n, -, d, o⟩ := exists_perm_fresh c c' A
  obtain ⟨g', U', f', -, -, d', o'⟩ := exists_perm_fresh c' (c.union n) B
  have := rk_mono ((V.lax s).inf_le ((perm g A).left κ) ((perm g' B).right ι))
  rw [rk_lax, ← tens, rk_tens (On.indep o o' (by grind)), Lax.map_left, Lax.map_right, ← move_lax, ← move_lax] at this
  simpa using this.trans_eq (congrArg rk (congrArg₂ tens (x g f) (y g' f')))

instance : Tensor (V.lin s) where
  rk_tens {ι κ _ _ S X Y} x y := by
    obtain ⟨Z, i⟩ : ∃ Z, X ⊓ Z = ⊥ ∧ rk X + rk Z = Nat.card ι := by
      obtain ⟨A, rfl⟩ := V.onto s X; obtain ⟨e, -, p⟩ := s.proj (A := A) trivial
      refine ⟨V.lax s e.ker, le_bot_iff.1 fun (m : ι → V.M) h => ?_, by simp [← e.rk_ker_add_range, add_comm, show e.range = A by ext; simp; grind]⟩
      have := (V.mem_value (A := e.ker) ⟨C.sub C.one p.1, by simp [p.2.2 _ (p.2.1 _)]⟩).1 h.2
      rw [V.sub C.one p.1, (V.mem_value p).1 h.1, one, sub_self] at this; exact this.symm
    obtain ⟨T, U, -, c, d, o, o'⟩ := (On.indep_compl x y).exists_countable
    obtain ⟨g, e, z⟩ := exists_perm_off c (On.mono o d.subset_compl_right) Z
    have a := V.le_rk_tens s z (Y := Y) (by simpa)
    have b := rk_sup_add_inf (X.tens Y) ((perm g Z).tens Y)
    have k := rk_mono (sup_le inf_le_right inf_le_right : X.tens Y ⊔ (perm g Z).tens Y ≤ Y.right ι)
    rw [tens_inf_tens, show X ⊓ perm g Z = ⊥ by simpa [e] using congrArg (perm g ·) i.1] at b
    have : rk ((⊥ : (V.lin s).Sub ι).tens (Y ⊓ Y)) ≤ _ := rk_mono inf_le_left
    simp only [rk_left, rk_right, rk_bot, Emb.rk_eq, ← i.2] at a k this
    linarith [V.le_rk_tens s x y]

theorem exists_hasValue (h : C.Has a) : ∃ a', HasValue (V.point s).toSpec a a' ∧ rk a'.range = C.rank a := by
  have k := C.pair C.one h
  have (m : ι → V.M) : V.act (Lin.Map.pair 1 a) m = Sum.elim m (V.act a m) := by
    have x := V.comp (C.ofMat .fst) k m; have y := V.comp (C.ofMat .snd) k m
    rw [show (Lin.Map.ofMat .fst).comp (.pair 1 a) = 1 by ext; simp, one, V.ofMat] at x
    rw [show (Lin.Map.ofMat .snd).comp (.pair 1 a) = a by ext; simp, V.ofMat] at y
    ext (i | i); exacts [by simpa using congr($x i).symm, by simpa using congr($y i).symm]
  have rel (x : ι → V.M) (y : κ → V.M) : (V.lax s a.graph).Rel x y ↔ V.act a x = y :=
    (V.mem_value (A := a.graph) (m := Sum.elim x y) ⟨C.comp k (C.ofMat .fst), by simp [Lin.Map.mem_graph], by
      simp +contextual [Lin.Map.mem_graph, funext_iff]⟩).trans (by simp [V.comp k (C.ofMat _), V.ofMat, this, funext_iff])
  obtain ⟨_, B, -, -, -, e, -, r⟩ := V.exists_exact s (A := ⊤) trivial h trivial
  refine ⟨⟨V.act a, _, rel⟩, .of_le fun x y => (rel x y).1, (V.rk_lift s (e.trans ?_)).trans (r rfl)⟩
  rw [value_top]; exact SetLike.ext fun _ => (Lin.Map.mem_image (L := V.lin s) (f := ⟨V.act a, _, rel⟩) (X := ⊤)).symm

def values (h : C.Splits P) : Class (V.lin s) where
  Mem X := ∃ A, P A ∧ V.point s A = X
  top := ⟨⊤, P.top, Lax.map_top _⟩
  inf := by rintro _ _ _ _ ⟨A, a, rfl⟩ ⟨B, b, rfl⟩; exact (V.exists_inf h a b).imp fun _ k => ⟨k.1, group_inj k.2⟩
  map := by rintro _ _ _ _ f _ ⟨A, a, rfl⟩; exact (V.exists_map h f a).imp fun _ k => ⟨k.1, group_inj k.2⟩
  comap := by
    rintro _ _ _ _ f _ ⟨A, a, rfl⟩; obtain ⟨K, m, k⟩ := V.exists_comap h f P.top a
    rw [value_top, top_inf_eq] at k; exact ⟨K, m, group_inj k⟩

end Vectors
end Category
end
end Maass.Reduction.ValuationRanks.Valuations

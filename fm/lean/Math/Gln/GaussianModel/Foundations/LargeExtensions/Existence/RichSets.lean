import Gln.GaussianModel.Foundations.LargeExtensions.Existence.Relations
import Gln.GaussianModel.Foundations.LargeExtensions.Existence.Substructure
import Gln.GaussianModel.Foundations.Classes.Countable

noncomputable section
namespace GaussianFoundations.Large.Rich
open Lin.Sub Set Filter Topology
variable {L : Lin} [World L] {ι κ : Type} [Finite ι] [Finite κ] {m m' : Extension L} {t : Set (El m)} (r : Rich t) {a b : El m}
include r

theorem two (ha : a ∈ t) (hb : b ∈ t) (c : El m) :
    ∃ (s : Set (El m)) (g : El m → El m), Keeps s g ∧ a ∈ s ∧ b ∈ s ∧ c ∈ s ∧ g c ∈ t ∧ g a = a ∧ g b = b :=
  let ⟨g, k, h, e⟩ := r {a, b, c} (by simp)
  ⟨_, g, k, by simp [*]⟩

theorem one (c : El m) : ∃ g : El m → El m, Keeps {c} g ∧ g c ∈ t := (r {c} (by simp)).imp fun _ h => ⟨h.1, h.2.1 c⟩

theorem base (X : L.Sub ι) : ∃ a ∈ t, a.get ι = m.base X := let ⟨_, k, h⟩ := r.one (.of (m.base X)); ⟨_, h, k.base rfl (by simp)⟩

def cls : Class m.N where
  Mem {ι} _ X := ∃ a ∈ t, a.get ι = X
  top {ι} _ := by simpa using r.base (ι := ι) ⊤
  inf := by
    rintro ι _ _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    obtain ⟨s, g, k, ha, hb, hc, h, e⟩ := r.two ha hb (.of (a.get ι ⊓ b.get ι))
    exact ⟨_, h, by simpa only [e] using (k.inf ha hb hc (El.get_of _).symm).symm⟩
  map := by
    rintro ι κ _ _ f _ ⟨a, ha, rfl⟩
    obtain ⟨s, g, k, ha, -, hc, h, e⟩ := r.two ha ha (.of ((a.get ι).map f))
    exact ⟨_, h, by simpa only [e] using (k.map ha hc (El.get_of _).symm).symm⟩
  comap := by
    rintro ι κ _ _ f _ ⟨a, ha, rfl⟩
    obtain ⟨s, g, k, ha, -, hc, h, e⟩ := r.two ha ha (.of ((a.get κ).comap f))
    exact ⟨_, h, by simpa only [e] using (k.comap ha hc (El.get_of _).symm).symm⟩

theorem cls_get (ha : a ∈ t) : r.cls (a.get ι) := ⟨a, ha, rfl⟩

theorem cls_sub (ha : a ∈ t) (n : ℕ) : r.cls (a.sub n) := by
  have := r.cls.reindex (e := (Finite.equivFin (Fin n)).symm.symm) (r.cls_get ha)
  rwa [eq_reindex.1 (rfl : a.get _ = _), Nat.card_fin] at this

theorem cls_perm (p) {X : m.N.Sub ι} : r.cls X → r.cls (perm p X) := by
  rintro ⟨a, ha, rfl⟩
  obtain ⟨s, g, k, ha, -, hc, h, e⟩ := r.two ha ha (.of (perm p (a.get ι)))
  exact ⟨_, h, by simpa only [e] using (k.perm_eq ha hc (El.get_of _).symm).symm⟩

theorem closed : r.cls.Closed := fun ι _ => IsSeqClosed.isClosed fun X Y h l => by
  choose a ha e using h
  obtain ⟨g, k, h, f⟩ := r (insert (.of Y) (range a)) ((countable_range a).insert _)
  refine ⟨_, h (.of Y), tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.2 ((tendsto_iff_dist_tendsto_zero.1 l).congr fun n => ?_)) l⟩
  simpa [f, ha, e] using (k.dist_eq (a := a n) (b := .of Y) (by simp) (by simp) ι).symm

theorem exists_bdl_sub_dist_le (ha : a ∈ t) (n : ℕ) {ε : ℝ} (p : 0 < ε) : ∃ b ∈ t, Bdl (b.sub n) ∧ dist (b.sub n) (a.sub n) ≤ ε := by
  obtain ⟨Z, b, d⟩ := Degrees.dense.exists_dist_lt (a.sub n) p
  obtain ⟨c, rfl⟩ : ∃ c : El m, c.sub n = Z := ⟨⟨Function.update ⊥ n Z, 0⟩, by simp⟩
  obtain ⟨s, g, k, ha, -, hc, h, e, -⟩ := r.two ha ha c
  have : dist ((g a).sub n) ((g c).sub n) = dist (a.sub n) (c.sub n) := k.two ha hc (.dist n _) rfl
  exact ⟨_, h, (k.one hc (.ht n _) ⟨b, le_rfl⟩).1, by rw [dist_comm, ← e, this]; exact d.le⟩

theorem div (D : L.Div) : ∃ a ∈ t, Same a.div (m.base.div D) :=
  let ⟨_, k, h⟩ := r.one ⟨⊥, m.base.div D⟩; ⟨_, h, k.one rfl (.div D) (Same.refl _)⟩

theorem add (ha : a ∈ t) (hb : b ∈ t) (x : ℝ) : ∃ c ∈ t, Same c.div (x • a.div + b.div) :=
  let ⟨_, _, k, ha, hb, hc, h, e⟩ := r.two ha hb ⟨⊥, x • a.div + b.div⟩
  ⟨_, h, by simpa [Symbol.Holds, e] using k.three ha hb hc (.add x) (Same.refl _)⟩

def representedDivisors : Submodule ℝ m.N.Div where
  carrier := {D | ∃ a ∈ t, Same a.div D}
  zero_mem' := by simpa using r.div 0
  add_mem' := fun ⟨_, ha, s⟩ ⟨_, hb, s'⟩ => let ⟨c, h, e⟩ := r.add ha hb 1; ⟨c, h, e.trans (by simpa using s.add s')⟩
  smul_mem' x _ := fun ⟨_, ha, s⟩ =>
    let ⟨_, hb, s'⟩ := r.div 0; let ⟨c, h, e⟩ := r.add ha hb x; ⟨c, h, e.trans (by simpa using (s.smul x).add s')⟩

theorem sup (ha : a ∈ t) (hb : b ∈ t) : ∃ c ∈ t, Same c.div (a.div ⊔ b.div) :=
  let ⟨_, _, k, ha, hb, hc, h, e⟩ := r.two ha hb ⟨⊥, a.div ⊔ b.div⟩
  ⟨_, h, by simpa [Symbol.Holds, e] using k.three ha hb hc .sup (Same.refl _)⟩

theorem sup_mem {D E} : D ∈ r.representedDivisors → E ∈ r.representedDivisors → D ⊔ E ∈ r.representedDivisors := fun ⟨_, ha, s⟩ ⟨_, hb, s'⟩ =>
  (r.sup ha hb).imp fun _ h => ⟨h.1, h.2.trans (s.sup s')⟩

def part {K : Lin} [World K] (χ : Ext K m.N) (Q : Submodule ℝ K.Div) (sup : ∀ {D E}, D ∈ Q → E ∈ Q → D ⊔ E ∈ Q) (named : ∀ D ∈ Q, χ.div D ∈ r.representedDivisors) :
    Part χ := by
  refine ⟨r.cls, r.closed, r.cls_perm, Q, sup, ?_⟩
  rintro ι κ _ _ _ _ D Y ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ q
  choose d hd same using fun i => named _ (q i)
  let C := ((Class.gen fun _ : Unit => a.get ι).adjoin fun _ : Unit => b.get ι).adjoin fun _ : Unit => Y
  have : Countable C.Members := (((Class.isCountable_gen _).adjoin _).adjoin _).members
  let s := insert a (insert b (range d)) ∪ range fun Z : C.Members => (⟨Function.update ⊥ Z.1 Z.2.1, 0⟩ : El m)
  have mem ⦃ι : Type⦄ [Finite ι] ⦃Z : m.N.Sub ι⦄ (z : C Z) : ∃ c ∈ s, c.get ι = Z := ⟨.of Z, .inr ⟨⟨_, _, C.reindex z⟩, rfl⟩, El.get_of Z⟩
  obtain ⟨g, k, h, fix⟩ := r s ((((countable_range d).insert b).insert a).union (countable_range _))
  obtain ⟨c, e⟩ := k.exists_emb C mem
  have y : C Y := Class.adjoin_self _ (fun _ : Unit => Y) ()
  refine ⟨⟨C, c, fun z => ?_, fun z ⟨T, l, n, o⟩ => ⟨T, l, n, fun p f => ?_⟩⟩,
    ⟨Class.le_adjoin _ _ (Class.le_adjoin _ _ (Class.gen_self (fun _ : Unit => a.get ι) ())), by simp [e, fix, s, ha]⟩,
    ⟨Class.le_adjoin _ _ (Class.adjoin_self _ (fun _ : Unit => b.get ι) ()), by simp [e, fix, s, hb]⟩, y, ?_, fun Z z => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := mem z; rw [e _ x hx]; exact k.ht_le hx
  · obtain ⟨x, hx, rfl⟩ := mem z; rw [e _ x hx, k.perm_eq hx hx (o p f)]
  · obtain ⟨x, hx, q⟩ := mem y; exact ⟨_, h x, by rw [← e _ x hx, q]⟩
  · obtain ⟨x, hx, rfl⟩ := mem z
    simpa [e _ x hx, fix, s, hd, Same.vol_eq same] using k.vol_eq hx (d := d) (by simp [s])

theorem exists_embedding_of_preserves_relations {g : El m → El m'} (k : Keeps t g) (φ : Ext m'.N m.N) : ∃ (P : Lin) (_ : World P) (i : Ext P m.N) (j : Ext P m'.N),
    (Neutral : Class P).HasSwaps ∧ i.Keeps ∧ j.Keeps ∧ ∀ a ∈ t, (∀ (ι : Type) [Finite ι], ∃ Z, i Z = a.get ι ∧ j Z = (g a).get ι) ∧
      ∀ V, Same a.div (φ.div V) → Same (g a).div V → ∃ U, i.div U = φ.div V ∧ j.div U = V := by
  let Q V := ∃ a ∈ t, Same a.div (φ.div V) ∧ Same (g a).div V
  have zero : Q 0 := let ⟨a, h, s⟩ := r.div 0; ⟨a, h, by simpa using s, by simpa [Symbol.Holds] using k.one h (.div 0) s⟩
  have add (x : ℝ) {U V} : Q U → Q V → Q (x • U + V) := fun ⟨a, ha, s, u⟩ ⟨b, hb, s', v⟩ =>
    let ⟨c, hc, e⟩ := r.add ha hb x
    ⟨c, hc, e.trans (by simpa using (s.smul x).add s'), Same.trans (k.three ha hb hc (.add x) e) ((u.smul x).add v)⟩
  have sup {U V} : Q U → Q V → Q (U ⊔ V) := fun ⟨a, ha, s, u⟩ ⟨b, hb, s', v⟩ =>
    let ⟨c, hc, e⟩ := r.sup ha hb
    ⟨c, hc, e.trans (φ.div_sup U V ▸ s.sup s'), Same.trans (k.three ha hb hc .sup e) (u.sup v)⟩
  let S : Submodule ℝ m'.N.Div := ⟨⟨⟨{V | Q V}, fun u v => by simpa using add 1 u v⟩, zero⟩, fun x _ u => by simpa using add x u zero⟩
  let A := r.part φ S sup fun V (h : Q V) => h.imp fun _ h => ⟨h.1, h.2.1⟩
  obtain ⟨c, e⟩ := k.exists_emb r.cls fun _ _ _ => id
  let F := c.compEmb A.up fun _ _ => A.up_mem
  have name {ι : Type} [Finite ι] (Z : A.lin.Sub ι) : ∃ a ∈ t, A.ext' Z = a.get ι ∧ F Z = (g a).get ι := by
    obtain ⟨a, h, q⟩ := A.up_mem Z; exact ⟨a, h, q.symm, (congrArg (c ·) q.symm).trans (e ι a h)⟩
  choose d hd s s' using fun D : A.lin.Div => show ∃ a ∈ t, Same a.div (A.ext'.div D) ∧ Same (g a).div (A.incl D) from A.div_mem D
  let j : WeakExt A.lin m'.N := ⟨F, fun {_ _ Z} b => by
    obtain ⟨a, h, p, q⟩ := name Z
    rw [← A.ext'.ht_eq b, p, q]; exact k.ht_le h (p ▸ b), A.incl, fun _ _ => rfl, fun _ => rfl, fun D Z => by
    obtain ⟨a, h, p, q⟩ := name Z
    rw [← A.ext'.vol_eq, p, q, ← Same.vol_eq fun i => s (D i), ← k.vol_eq h fun i => hd (D i)]; exact (Same.vol_eq (fun i => s' (D i)) _).symm, fun π Z => by
    obtain ⟨a, h, p, q⟩ := name Z; obtain ⟨b, h', p', q'⟩ := name (perm π Z)
    rw [q, q', k.perm_eq h h' (by rw [← p, ← p', Ext.map_perm])]⟩
  have keeps : j.Keeps := fun ι _ D w x y R' R l b => by
    obtain ⟨a', h', p', (q' : j _ = _)⟩ := name R'; obtain ⟨a, h, p, (q : j _ = _)⟩ := name R
    rw [q, q']
    exact (Same.bound_iff fun i => s' (D i)).1 (k.bound h' h (fun i => hd (D i)) l ((Same.bound_iff fun i => s (D i)).2 (p ▸ p' ▸ A.keeps l b)))
  exact ⟨_, _, A.ext', keeps.ext, A.hasSwaps m.swaps, A.keeps, keeps, fun a h => ⟨fun ι _ => ⟨r.cls.toLin _ (r.cls_get h), rfl, e ι a h⟩,
    fun V s s' => ⟨⟨_, V, ⟨a, h, s, s'⟩, rfl⟩, rfl, rfl⟩⟩⟩

end GaussianFoundations.Large.Rich

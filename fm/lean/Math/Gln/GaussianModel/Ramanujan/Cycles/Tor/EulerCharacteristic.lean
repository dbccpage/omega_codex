import Gln.GaussianModel.Ramanujan.Cycles.Tor.Defs
import Gln.GaussianModel.Ramanujan.Cycles.Subquotients

noncomputable section
namespace RamanujanBound.Variety
open Function CategoryTheory Tor Filter
variable {k k' : Type} [CommRing k] [CommRing k'] {X : Variety k} {Y : Variety k'} {B : Type*} [AddCommGroup B] {S U : Set X.Point}
  {l l' : X.Mod → B} {H H' : ℕ → X.Mod} {K L : X.Chain} {V W P Q : X.Mod}

namespace Tor

theorem Short.isExt {u : P ⟶ V} {v : V ⟶ W} (h : Short u v) : Mod.IsExt P V W := ⟨u, v, h.1, h.2, h.3⟩

theorem short_sub (V : X.Mod) (R : Submodule X.A V) [V.Homog R] : Short (V.incl R) (V.toQuot R) :=
  ⟨Subtype.val_injective, LinearMap.exact_subtype_mkQ R, R.mkQ_surjective⟩

theorem short_ker {v : V ⟶ W} (h : Surjective v.hom) : Short (V.incl v.hom.ker) v :=
  ⟨Subtype.val_injective, LinearMap.exact_subtype_ker_map _, h⟩

theorem short_image (v : V ⟶ W) : Short (V.incl v.hom.ker) (Mod.toImage v) :=
  ⟨Subtype.val_injective, fun m => Subtype.ext_iff.trans (LinearMap.exact_subtype_ker_map v.hom m), Mod.toImage_surjective v⟩

theorem exists_lift (u : V ⟶ P) {i : W ⟶ P} (hi : Injective i.hom) (h : ∀ m, ∃ n, i n = u m) : ∃ v : V ⟶ W, ∀ m, i (v m) = u m :=
  (Mod.exists_lift u hi h).imp fun _ e m => by subst e; rfl

theorem exists_desc (u : V ⟶ P) {p : V ⟶ W} (hp : Surjective p.hom) (h : ∀ m, p m = 0 → u m = 0) : ∃ v : W ⟶ P, ∀ m, v (p m) = u m :=
  (Mod.exists_desc u hp h).imp fun _ e m => by subst e; rfl

theorem iso_of_surj {a : P ⟶ V} {b : P ⟶ W} (ha : Surjective a.hom) (hb : Surjective b.hom) (h : ∀ m, a m = 0 ↔ b m = 0) :
    Nonempty (V ≅ W) := by
  obtain ⟨v, e⟩ := exists_desc b ha fun m => (h m).1
  exact ⟨Mod.isoOfBijective v ⟨(injective_iff_map_eq_zero _).2 (ha.forall.2 fun m z => (h m).2 (e m ▸ z)), hb.forall.2 fun m => ⟨_, e m⟩⟩⟩

theorem isoOn_fibre {a : V ⟶ Q} {b : W ⟶ Q} {p : P ⟶ V} {q : P ⟶ W} (c : ∀ r, a (p r) = b (q r)) (i : ∀ r, p r = 0 → q r = 0 → r = 0)
    (s : ∀ x y, a x = b y → ∃ r, p r = x) (h : X.IsoOn U b.hom) : X.IsoOn U p.hom := by
  refine .mk (injOn_iff.2 fun x hx r e => ?_) (surjOn_iff.2 fun x hx m => ?_)
  · obtain ⟨t, n, z⟩ := injOn_iff.1 h.inj x hx (q r) (by rw [← c, e, map_zero])
    exact ⟨t, n, i _ (by rw [map_smul, e, smul_zero]) (by rw [map_smul, z])⟩
  · obtain ⟨t, n, y, e⟩ := surjOn_iff.1 h.surj x hx (a m)
    exact ⟨t, n, s _ y (by rw [e, map_smul])⟩

theorem null_of_disjoint (h : Disjoint .univ (X.supp V)) : X.Null V := V.null_iff.2 (Set.univ_disjoint.1 h)

end Tor

theorem altSum_eq_sum {N : ℕ} (h : ∀ n ≥ N, l (H n) = 0) : altSum l H = ∑ n ∈ .range N, (-1 : ℤ) ^ n • l (H n) :=
  finsum_eq_sum_of_support_subset _ fun n hn => by
    by_contra c
    exact hn (by simp [h n (by simpa using c)])

theorem altSum_congr {l' : Y.Mod → B} {H' : ℕ → Y.Mod} (h : ∀ n, l (H n) = l' (H' n)) : altSum l H = altSum l' H' := by simp only [altSum, h]
theorem altSum_eq_zero (h : ∀ n, l (H n) = 0) : altSum l H = 0 := altSum_eq_sum (N := 0) fun n _ => h n

theorem altSum_eq_first (h : ∀ n, l (H (n + 1)) = 0) : altSum l H = l (H 0) :=
  (altSum_eq_sum (N := 1) (by rintro (_ | n) c; exacts [absurd c (by simp), h n])).trans (by simp)

theorem map_altSum {B' F : Type*} [AddCommGroup B'] [FunLike F B B'] [AddMonoidHomClass F B B'] (φ : F) (h : ∀ᶠ n in atTop, l (H n) = 0) :
    φ (altSum l H) = altSum (fun V => φ (l V)) H := by
  obtain ⟨N, h⟩ := eventually_atTop.1 h
  rw [altSum_eq_sum h, altSum_eq_sum (N := N) fun n c => by rw [h n c, map_zero]]
  simp only [map_sum, map_zsmul]

theorem altSum_add (h : ∀ᶠ n in atTop, l (H n) = 0) (h' : ∀ᶠ n in atTop, l' (H n) = 0) :
    altSum (fun V => l V + l' V) H = altSum l H + altSum l' H := by
  obtain ⟨N, h⟩ := eventually_atTop.1 (h.and h')
  rw [altSum_eq_sum fun n c => (h n c).1, altSum_eq_sum fun n c => (h n c).2, altSum_eq_sum (N := N) fun n c => by simp [h n c]]
  simp only [smul_add, Finset.sum_add_distrib]

theorem FinOn.zero (h : FinOn S H) (hl : IsAdditive U l) : ∀ᶠ n in atTop, l (H n) = 0 := h.null.mono fun _ => hl.null
theorem FinOn.mono (h : FinOn S H) (le : S ⊆ U) : FinOn U H := ⟨fun n => (h.each n).mono le, h.null⟩

namespace Mod.Like

theorem of_isoOn (u : V ⟶ W) (h : X.IsoOn U u.hom) : Like U V W := ⟨V, 𝟙 V, u, .of_bijective bijective_id, h⟩
theorem of_iso (e : V ≅ W) : Like U V W := of_isoOn e.hom (.of_bijective (equiv e).bijective)
theorem symm (h : Like U V W) : Like U W V := let ⟨P, u, v, a, b⟩ := h; ⟨P, v, u, b, a⟩
theorem mono (h : Like U V W) (le : S ⊆ U) : Like S V W := let ⟨P, u, v, a, b⟩ := h; ⟨P, u, v, a.mono le, b.mono le⟩

theorem trans (h : Like U V W) (h' : Like U W P) : Like U V P := by
  obtain ⟨R, u, a, hu, ha⟩ := h
  obtain ⟨Q, b, v, hb, hv⟩ := h'
  let d := fst R Q ≫ a - snd R Q ≫ b
  let p : ker d ⟶ R := incl .. ≫ fst R Q
  let q : ker d ⟶ Q := incl .. ≫ snd R Q
  have c (r : ker d) : a (p r) = b (q r) := sub_eq_zero.1 r.2
  exact ⟨_, p ≫ u, q ≫ v,
    hu.comp (isoOn_fibre c (fun _ x y => Subtype.ext (Prod.ext x y)) (fun x y e => ⟨⟨(x, y), sub_eq_zero.2 e⟩, rfl⟩) hb),
    hv.comp (isoOn_fibre (fun r => (c r).symm) (fun _ x y => Subtype.ext (Prod.ext y x)) (fun x y e => ⟨⟨(y, x), sub_eq_zero.2 e.symm⟩, rfl⟩) ha)⟩

theorem supp (h : Like U V W) : U ∩ X.supp V = U ∩ X.supp W := let ⟨_, _, _, a, b⟩ := h; a.supp.symm.trans b.supp
theorem disjoint_iff (h : Like U V W) : Disjoint U (X.supp V) ↔ Disjoint U (X.supp W) := by simp only [Set.disjoint_iff_inter_eq_empty, h.supp]
theorem null (h : Like .univ V W) (n : X.Null V) : X.Null W := null_of_disjoint (h.disjoint_iff.1 (by simp [n.supp_eq]))

variable [IsNoetherianRing X.A]

protected theorem _root_.RamanujanBound.Variety.Mod.Like.on (h : Like .univ V W) (hV : V.IsCoherentSupportedIn S) : W.IsCoherentSupportedIn S :=
  let ⟨_, u, v, a, b⟩ := h; (hV.of_injOn u a.inj).of_surjOn v b.surj

theorem apply_eq (h : Like .univ V W) (hl : IsAdditive S l) (hV : V.IsCoherentSupportedIn S) : l V = l W :=
  let ⟨_, u, v, a, b⟩ := h
  (hl.of_isoOn (hV.of_injOn u a.inj) u a).symm.trans (hl.of_isoOn (hV.of_injOn u a.inj) v b)

theorem apply_near (h : Like U V W) (hl : IsAdditive S l) (z : ∀ P : X.Mod, P.IsCoherentSupportedIn S → Disjoint U (X.supp P) → l P = 0) (hV : V.IsCoherentSupportedIn S)
    (hW : W.IsCoherentSupportedIn S) : l V = l W := by
  have one {P Q : X.Mod} (u : P ⟶ Q) (a : X.IsoOn U u.hom) (hP : P.IsCoherentSupportedIn S) (hQ : Q.IsCoherentSupportedIn S) : l P = l Q := by
    rw [← sub_eq_zero, ← hl.ker_sub_coker hP hQ u, z (ker u) (hP.sub _) (injOn_iff_disjoint.1 a.inj),
      z (coker u) (hQ.quot _) (surjOn_iff_disjoint.1 a.surj), sub_self]
  obtain ⟨P, u, v, a, b⟩ := h
  have o : (image (pair u v)).IsCoherentSupportedIn S := (hV.prod hW).sub _
  have s : X.SurjOn U (toImage (pair u v)).hom := .of_surjective (toImage_surjective _)
  exact (one (incl .. ≫ fst V W) (.of_comp_right (by exact a) s) o hV).symm.trans (one (incl .. ≫ snd V W) (.of_comp_right (by exact b) s) o hW)

end Mod.Like

theorem FinOn.of_like [IsNoetherianRing X.A] (h : FinOn S H) (e : ∀ n, Mod.Like .univ (H n) (H' n)) : FinOn S H' :=
  ⟨fun n => (e n).on (h.each n), h.null.mono fun n => (e n).null⟩

theorem FinOn.altSum_like [IsNoetherianRing X.A] (h : FinOn S H) (hl : IsAdditive S l) (e : ∀ n, Mod.Like .univ (H n) (H' n)) :
    altSum l H = altSum l H' := altSum_congr fun n => (e n).apply_eq hl (h.each n)

namespace Chain

theorem Hom.mem_cycles (u : K.Hom L) {n : ℕ} {m} (h : m ∈ K.cycles n) : u.app n m ∈ L.cycles n := by
  cases n with
  | zero => trivial
  | succ n => exact (u.comm n m).trans (by rw [show K.d n m = 0 from h, map_zero])

theorem Hom.like (u : K.Hom L) (h : ∀ n, X.IsoOn U (u.app n).hom) (n : ℕ) : Mod.Like U (K.H n) (L.H n) := by
  obtain ⟨v, e⟩ := exists_desc (Mod.subMap (u.app n) (K.cycles n) (L.cycles n) (fun _ => u.mem_cycles) ≫ L.toH n) (K.toH_surjective n)
    fun z hz => by
      obtain ⟨m, e⟩ := K.toH_eq_zero.1 hz
      exact L.toH_eq_zero.2 ⟨_, (u.comm n m).trans (congrArg _ e)⟩
  refine .of_isoOn v (.mk (injOn_iff.2 fun x hx => (K.toH_surjective n).forall.2 fun z hz => ?_)
    (surjOn_iff.2 fun x hx => (L.toH_surjective n).forall.2 fun z => ?_))
  · obtain ⟨m, (hm : _ = u.app n z.1)⟩ := L.toH_eq_zero.1 ((e z).symm.trans hz)
    obtain ⟨a, na, w, hw⟩ := surjOn_iff.1 (h (n + 1)).surj x hx m
    obtain ⟨b, nb, hb⟩ := injOn_iff.1 (h n).inj x hx (K.d n w - a • z.1) (by rw [map_sub, ← u.comm, hw, map_smul, map_smul, hm, sub_self])
    rw [smul_sub, sub_eq_zero, smul_smul, ← map_smul] at hb
    exact ⟨b * a, x.isPrime.mul_notMem nb na, by rw [← map_smul]; exact K.toH_eq_zero.2 ⟨_, hb⟩⟩
  · obtain ⟨a, na, w, c, hw⟩ : ∃ a ∉ x.ideal, ∃ w ∈ K.cycles n, u.app n w = a • z.1 := by
      obtain ⟨a, na, w, hw⟩ := surjOn_iff.1 (h n).surj x hx z.1
      cases n with
      | zero => exact ⟨a, na, w, trivial, hw⟩
      | succ n =>
        obtain ⟨b, nb, hb⟩ := injOn_iff.1 (h n).inj x hx (K.d n w) (by rw [← u.comm, hw]; exact (a • z).2)
        exact ⟨b * a, x.isPrime.mul_notMem nb na, b • w, (map_smul ..).trans hb, by rw [map_smul, hw, smul_smul]⟩
    exact ⟨a, na, _, (e ⟨w, c⟩).trans ((congrArg (L.toH n).hom (Subtype.ext (by exact hw))).trans (map_smul _ a z))⟩

theorem nonempty_iso_map (K : X.Chain) (F : X.Mod ⥤ Y.Mod) [F.PreservesZeroMorphisms]
    (h : ∀ {U V W : X.Mod} (u : U ⟶ V) (v : V ⟶ W), Exact u.hom v.hom → Exact (F.map u).hom (F.map v).hom) (n : ℕ) :
    Nonempty ((K.map F).H n ≅ F.obj (K.H n)) := by
  have surj {V W : X.Mod} (u : V ⟶ W) (s : Surjective u.hom) : Surjective (F.map u).hom := fun m =>
    (h u (0 : W ⟶ W) (fun m => by simpa using s m) m).1 (by simp)
  let i := (K.obj n).incl (K.cycles n)
  let d := Mod.lift (K.d n) (K.cycles n) (K.d_mem n)
  have inj : Injective (F.map i).hom := (injective_iff_map_eq_zero _).2 fun m e => by
    obtain ⟨z, rfl⟩ := (h (0 : K.obj n ⟶ _) i ((LinearMap.exact_zero_iff_injective _ _).2 Subtype.val_injective) m).1 e
    rw [F.map_zero]; rfl
  have range (m) : m ∈ (K.map F).cycles n ↔ ∃ z, F.map i z = m := by
    cases n with
    | zero => exact iff_of_true trivial (surj i (fun m => ⟨⟨m, trivial⟩, rfl⟩) m)
    | succ n => exact h i (K.d n) (LinearMap.exact_subtype_ker_map _) m
  have comp (m) : F.map (K.d n) m = F.map i (F.map d m) := congr($(F.map_comp d i).hom m)
  have (L : Y.Chain) : (L.obj n).Homog (L.cycles n) := inferInstance
  refine iso_of_surj (a := @Mod.lift _ _ _ _ _ (F.map i) _ (this (K.map F)) (fun z => (range _).2 ⟨z, rfl⟩) ≫ (K.map F).toH n)
    (((K.map F).toH_surjective n).comp fun z => ((range _).1 z.2).imp fun _ => Subtype.ext) (surj _ (K.toH_surjective n)) fun z => ?_
  refine (K.map F).toH_eq_zero.trans (.trans (exists_congr fun m => ?_) (h d (K.toH n) (LinearMap.exact_map_mkQ_range _) z).symm)
  rw [← inj.eq_iff, ← comp]; rfl

theorem supp_H (n : ℕ) : X.supp (K.H n) ⊆ X.supp (K.obj n) := (supp_subset_of_surjective _ (K.toH_surjective n)).trans (supp_sub _)

theorem disjoint_H {n : ℕ} : Disjoint U (X.supp (K.H (n + 1))) ↔ X.ExactOn U (K.d (n + 1)).hom (K.d n).hom :=
  ((exactOn_iff_surjOn (K.dd n)).trans surjOn_iff_disjoint).symm

theorem exists_H_to {n : ℕ} {p : K.obj n ⟶ Q} (e : Exact (K.d n).hom p.hom) : ∃ j : K.H n ⟶ Q, Injective j.hom ∧ ∀ z, j (K.toH n z) = p z.1 := by
  obtain ⟨j, h⟩ := exists_desc ((K.obj n).incl _ ≫ p) (K.toH_surjective n) fun z h => (e _).2 (K.toH_eq_zero.1 h)
  exact ⟨j, (injective_iff_map_eq_zero _).2 ((K.toH_surjective n).forall.2 fun z c => K.toH_eq_zero.2 ((e _).1 ((h z).symm.trans c))), h⟩

theorem nonempty_H_zero {p : K.obj 0 ⟶ Q} (e : Exact (K.d 0).hom p.hom) (s : Surjective p.hom) : Nonempty (K.H 0 ≅ Q) :=
  let ⟨j, i, h⟩ := exists_H_to e
  ⟨Mod.isoOfBijective j ⟨i, s.forall.2 fun m => ⟨_, h ⟨m, trivial⟩⟩⟩⟩

theorem exists_H_succ {n : ℕ} {p : K.obj (n + 1) ⟶ Q} (e : Exact (K.d (n + 1)).hom p.hom) (s : Surjective p.hom) (q : Q ⟶ P)
    (c : ∀ m, q (p m) = 0 ↔ K.d n m = 0) : ∃ j : K.H (n + 1) ⟶ Q, Injective j.hom ∧ Exact j.hom q.hom := by
  obtain ⟨j, i, h⟩ := exists_H_to e
  refine ⟨j, i, fun m => ⟨?_, ?_⟩⟩
  · obtain ⟨m, rfl⟩ := s m
    exact fun z => ⟨_, h ⟨m, (c m).1 z⟩⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨z, rfl⟩ := K.toH_surjective _ z
    rw [h, c]; exact z.2

variable (K) in
structure Split where
  B : ℕ → X.Mod
  C : ℕ → X.Mod
  i (n : ℕ) : B n ⟶ K.obj n
  p (n : ℕ) : K.obj n ⟶ C n
  q (n : ℕ) : C (n + 1) ⟶ B n
  short (n : ℕ) : Short (i n) (p n)
  surj (n : ℕ) : Surjective (q n).hom
  comp (n : ℕ) : p (n + 1) ≫ q n ≫ i n = K.d n

variable (K) in
theorem nonempty_split : Nonempty K.Split :=
  ⟨{  B n := Mod.image (K.d n)
      C n := Mod.coker (K.d n)
      i _ := Mod.incl ..
      p _ := Mod.toQuot ..
      q n := Mod.desc (Mod.toImage (K.d n)) _ (by rintro _ ⟨m, rfl⟩; exact Subtype.ext (K.dd n m))
      short _ := short_sub ..
      surj n := (Mod.toImage_surjective (K.d n)).forall.2 fun m => ⟨Submodule.Quotient.mk m, rfl⟩
      comp _ := rfl }⟩

namespace Split
variable (s : K.Split) (n : ℕ)

theorem exact : Exact (K.d n).hom (s.p n).hom := fun m => by
  rw [← s.comp]; exact ((s.short n).exact m).trans ((s.surj n).comp (s.short _).surj).exists

theorem first : Nonempty (K.H 0 ≅ s.C 0) := nonempty_H_zero (s.exact 0) (s.short 0).surj

theorem next : ∃ j : K.H (n + 1) ⟶ s.C (n + 1), Short j (s.q n) :=
  (exists_H_succ (s.exact _) (s.short _).surj (s.q n) fun _ => by rw [← s.comp]; exact (map_eq_zero_iff _ (s.short n).inj).symm).imp
    fun _ h => ⟨h.1, h.2, s.surj n⟩

end Split

theorem Resolves.like {e : K.obj 0 ⟶ V} (h : K.Resolves e U) : Mod.Like U (K.H 0) V := by
  have le : (K.d 0).hom.range ≤ e.hom.ker := by rintro _ ⟨m, rfl⟩; exact h.zero m
  obtain ⟨i⟩ := nonempty_H_zero (K := K) (p := Mod.toQuot _ (K.d 0).hom.range) (LinearMap.exact_map_mkQ_range _) (Submodule.mkQ_surjective _)
  exact (Mod.Like.of_iso i).trans (.of_isoOn (Mod.desc e _ le)
    (.mk ((exactOn_iff_injOn le).1 h.first) (SurjOn.of_comp (f := Submodule.mkQ _) (by exact h.surj))))

theorem Resolves.null {e : K.obj 0 ⟶ V} (h : K.Resolves e .univ) (n : ℕ) : X.Null (K.H (n + 1)) := null_of_disjoint (disjoint_H.2 (h.exact n))

variable [IsNoetherianRing X.A]

theorem on_H {n : ℕ} (h : (K.obj n).IsCoherentSupportedIn S) : (K.H n).IsCoherentSupportedIn S := (h.sub _).of_surjective _ (K.toH_surjective n)
theorem coherent_H {n : ℕ} (h : X.Coherent (K.obj n)) : X.Coherent (K.H n) := (on_H ⟨h, le_rfl⟩).coherent
theorem finOn_H (h : FinOn S K.obj) : FinOn S K.H := ⟨fun n => on_H (h.each n), h.null.mono fun _ z => (on_H (.of_null z)).null⟩

theorem altSum_H (hl : IsAdditive S l) (h : FinOn S K.obj) : altSum l K.H = altSum l K.obj := by
  obtain ⟨s⟩ := K.nonempty_split
  have e (N : ℕ) : ∑ n ∈ .range (N + 1), (-1 : ℤ) ^ n • l (K.obj n) = ∑ n ∈ .range (N + 1), (-1 : ℤ) ^ n • l (K.H n) + (-1 : ℤ) ^ N • l (s.B N) := by
    induction N with
    | zero => simp [hl.ext (h.each 0) (s.short 0).isExt, (Mod.Like.of_iso s.first.some).apply_eq hl (on_H (h.each 0)), add_comm]
    | succ N ih =>
      obtain ⟨j, hj⟩ := s.next N
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ _ (N + 1), hl.ext (h.each _) (s.short _).isExt,
        hl.ext ((h.each _).right (s.short _).isExt) hj.isExt]
      module
  obtain ⟨N, z⟩ := eventually_atTop.1 (h.null.and ((finOn_H h).zero hl))
  rw [altSum_eq_sum (N := N + 1) fun n _ => (z n (by omega)).2, altSum_eq_sum (N := N + 1) fun n _ => hl.null (z n (by omega)).1, e,
    hl.null ((z N le_rfl).1.of_injective _ (s.short N).inj), smul_zero, add_zero]

theorem Resolves.finOn {e : K.obj 0 ⟶ V} (h : K.Resolves e .univ) (hV : V.IsCoherentSupportedIn S) : FinOn S K.H :=
  ⟨by rintro (_ | n); exacts [h.like.symm.on hV, .of_null (h.null n)],
    eventually_atTop.2 ⟨1, by rintro (_ | n) c; exacts [absurd c (by simp), h.null n]⟩⟩

theorem Resolves.altSum_eq {e : K.obj 0 ⟶ V} (h : K.Resolves e .univ) (hl : IsAdditive S l) (hV : V.IsCoherentSupportedIn S) : altSum l K.H = l V :=
  (altSum_eq_first fun n => hl.null (h.null n)).trans (h.like.symm.apply_eq hl hV).symm

end Chain
end RamanujanBound.Variety

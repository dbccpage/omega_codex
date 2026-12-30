import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.DimensionShifting

noncomputable section
namespace RamanujanBound.Variety.Shift
open Function
variable {k k' R : Type} [CommRing k] [CommRing k'] [CommRing R] {X : Variety k} {Y : Variety k'} {f : Map Y X} {τ : R →+* Y.A} {L : Type}
  [AddCommGroup L] [Module R L] {i n : ℕ}

section
variable {M N P : Type} [AddCommGroup M] [Module X.A M] [AddCommGroup N] [Module X.A N] [AddCommGroup P] [Module X.A P]
  {p : M →ₗ[X.A] N} {q : N →ₗ[X.A] P}

theorem null_comp (hq : X.Null q.ker) (hp : X.Null p.ker) : X.Null (q ∘ₗ p).ker :=
  null_submodule.2 fun m z => mem_torsion_of_smul fun a ha =>
    (null_submodule.1 hq (show p m ∈ q.ker from z) a ha).imp fun _ e => null_submodule.1 hp (by simpa using e)

theorem exact_quot (E : X.ShortExact p q) : X.ShortExact p ((q ∘ₗ p).range.mkQ ∘ₗ q) where
  inj := E.inj
  comp m := map_mem_torsion (q ∘ₗ p).range.mkQ (E.comp m)
  exact n z a ha := by
    obtain ⟨m, e⟩ := (Submodule.Quotient.mk_eq_zero _).1 z
    obtain ⟨r, m', e'⟩ := E.exact (n - p m) (by rw [map_sub]; exact sub_eq_zero.2 e.symm) a ha
    exact ⟨r, m' + a ^ r • m, by simp [e', smul_sub]⟩
  surj x a ha := by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
    obtain ⟨r, n, e⟩ := E.surj x a ha
    exact ⟨r, n, by simp [e]⟩
end

variable (f τ L) in
structure Arr where
  M : Type
  N : Type
  [group : AddCommGroup M]
  [module : Module X.A M]
  [group' : AddCommGroup N]
  [module' : Module Y.A N]
  u : L →ₛₗ[τ] M →ₛₗ[f.ring] N

attribute [instance] Arr.group Arr.module Arr.group' Arr.module'

@[ext] structure Hom (A B : Arr f τ L) where
  l : A.M →ₗ[X.A] B.M
  r : A.N →ₗ[Y.A] B.N
  comm (x : L) (m : A.M) : B.u x (l m) = r (A.u x m)

variable {A A' B B' C : Arr f τ L}

def Hom.comp (q : Hom B C) (p : Hom A B) : Hom A C := ⟨q.l ∘ₗ p.l, q.r ∘ₗ p.r, by simp [p.comm, q.comm]⟩
def Arr.id (A : Arr f τ L) : Hom A A := ⟨.id, .id, fun _ _ => rfl⟩

def Hom.coker (p : Hom A B) : Arr f τ L where
  M := B.M ⧸ p.l.range
  N := B.N ⧸ p.r.range
  u.toFun x := Submodule.mapQ _ _ (B.u x) (by rintro _ ⟨m, rfl⟩; simp [p.comm])
  u.map_add' _ _ := Submodule.linearMap_qext _ (LinearMap.ext fun _ => by simp)
  u.map_smul' _ _ := Submodule.linearMap_qext _ (LinearMap.ext fun _ => by simp)

def Hom.π (p : Hom A B) : Hom B p.coker := ⟨Submodule.mkQ _, Submodule.mkQ _, fun _ _ => rfl⟩

theorem Hom.exists_coker (p : Hom A B) (p' : Hom A' B') (a : Hom A A') (b : Hom B B') (h : b.comp p = p'.comp a) :
    ∃ c : Hom p.coker p'.coker, c.comp p.π = p'.π.comp b :=
  ⟨⟨Submodule.mapQ _ _ b.l (by rintro _ ⟨m, rfl⟩; exact ⟨a.l m, congr(($h).l m).symm⟩),
    Submodule.mapQ _ _ b.r (by rintro _ ⟨m, rfl⟩; exact ⟨a.r m, congr(($h).r m).symm⟩),
    by rintro x ⟨m⟩; exact congrArg p'.r.range.mkQ (b.comm x m)⟩, rfl⟩

def Hom.Mono (p : Hom A B) : Prop := X.Null p.l.ker ∧ Y.Null p.r.ker

def Arr.hull (A : Arr f τ L) : Arr f τ L :=
  ⟨Hull A.M (gen X), Hull A.N fun j => f.ring (gen X j), (hullMap fun _ => rfl).comp A.u⟩

def Arr.η (A : Arr f τ L) : Hom A A.hull := ⟨toHull _ _, toHull _ _, fun x m => hullMap_toHull (fun _ => rfl) (A.u x) m⟩

theorem Arr.mono (A : Arr f τ L) : A.η.Mono := ⟨(covers X).null _, ((covers X).map f).null _⟩

def Hom.hull (p : Hom A B) : Hom A.hull B.hull :=
  ⟨hullMap (σ := .id _) (fun _ => rfl) p.l, hullMap (σ := .id _) (fun _ => rfl) p.r,
    fun x => hullMap_square (σ := .id _) (τ' := .id _) _ _ (fun _ => rfl) (fun _ => rfl) _ _ _ _ (p.comm x)⟩

theorem Hom.hull_η (p : Hom A B) : p.hull.comp A.η = B.η.comp p :=
  Hom.ext (LinearMap.ext (hullMap_toHull (σ := .id _) (fun _ => rfl) p.l)) (LinearMap.ext (hullMap_toHull (σ := .id _) (fun _ => rfl) p.r))

structure Seq (A : Arr f τ L) where
  {B : Arr f τ L}
  {C : Arr f τ L}
  p : Hom A B
  q : Hom B C
  E : X.ShortExact p.l q.l
  F : Y.ShortExact p.r q.r

def Hom.Mono.seq {p : Hom A B} (h : p.Mono) : Seq A := ⟨p, p.π, .coker h.1, .coker h.2⟩

variable (f τ L i n) in
structure Trans where
  app (A : Arr f τ L) : X.H i A.M →ₛₗ[f.ring] Y.H n A.N
  natural {A B : Arr f τ L} (p : Hom A B) (c : X.H i A.M) : app B (X.mapH i p.l c) = Y.mapH n p.r (app A c)

namespace Trans
variable {T : Trans f τ L i n} {S : Seq A} {c : X.H (i + 1) A.M} {d d' : Y.H (n + 1) A.N}

variable (T S c d) in
def Rel : Prop := ∃ b, S.E.δ i b = c ∧ S.F.δ n (T.app S.C b) = d

theorem δ_eq_zero (T : Trans f τ L i n) (S : Seq A) {b} (h : S.E.δ i b = 0) : S.F.δ n (T.app S.C b) = 0 := by
  obtain ⟨b, rfl⟩ := (S.E.exact₃ i b).1 h
  rw [T.natural, (S.F.exact₃ n).apply_apply_eq_zero]

theorem Rel.unique : T.Rel S c d → T.Rel S c d' → d = d' := by
  rintro ⟨b, rfl, rfl⟩ ⟨b', e, rfl⟩
  simpa [sub_eq_zero] using T.δ_eq_zero S (b := b - b') (by simp [e])

theorem exists_rel (T : Trans f τ L i n) (S : Seq A) (h : X.mapH (i + 1) S.p.l c = 0) : ∃ d, T.Rel S c d :=
  let ⟨b, e⟩ := (S.E.exact₁ i c).1 h; ⟨_, b, e, rfl⟩

theorem Rel.map (h : T.Rel S c d) (S' : Seq A') (a : Hom A A') (b : Hom S.B S'.B) (e : b.comp S.p = S'.p.comp a)
    (e' : ∃ w : Hom S.C S'.C, w.comp S.q = S'.q.comp b) : T.Rel S' (X.mapH _ a.l c) (Y.mapH _ a.r d) := by
  obtain ⟨x, rfl, rfl⟩ := h
  obtain ⟨w, e'⟩ := e'
  refine ⟨_, (S.E.mapH_δ S'.E a.l b.l w.l (fun m => congr(($e).l m)) (fun m => congr(($e').l m)) x).symm, ?_⟩
  rw [T.natural, S.F.mapH_δ S'.F a.r b.r w.r (fun m => congr(($e).r m)) fun m => congr(($e').r m)]

theorem Rel.map_id (h : T.Rel S c d) (S' : Seq A) (b : Hom S.B S'.B) (e : b.comp S.p = S'.p)
    (e' : ∃ w : Hom S.C S'.C, w.comp S.q = S'.q.comp b) : T.Rel S' c d := by
  simpa [Arr.id] using h.map S' A.id b e e'

theorem Rel.hull (h : T.Rel S c d) (h' : T.Rel A.mono.seq c d') : d = d' := by
  have m : S.p.Mono := ⟨null_submodule.2 S.E.inj, null_submodule.2 S.F.inj⟩
  have m' : (S.B.η.comp S.p).Mono := ⟨null_comp S.B.mono.1 m.1, null_comp S.B.mono.2 m.2⟩
  let S' : Seq A := ⟨S.p, (S.q.comp S.p).π.comp S.q, exact_quot S.E, exact_quot S.F⟩
  obtain ⟨d₀, h₀⟩ := T.exists_rel (c := c) m.seq (by obtain ⟨b, rfl, -⟩ := h; exact (S.E.exact₁ i).apply_apply_eq_zero b)
  exact ((h.map_id S' S.B.id rfl ⟨(S.q.comp S.p).π, rfl⟩).unique (h₀.map_id S' S.B.id rfl (S.p.exists_coker (S.q.comp S.p) A.id S.q rfl))).trans <|
    (h₀.map_id m'.seq S.B.η rfl (S.p.exists_coker _ A.id _ rfl)).unique
      (h'.map_id m'.seq S.p.hull S.p.hull_η (A.η.exists_coker _ A.id _ S.p.hull_η))

variable (T)

theorem exists_succ (A : Arr f τ L) : ∃ v : X.H (i + 1) A.M →ₛₗ[f.ring] Y.H (n + 1) A.N, ∀ c, T.Rel A.mono.seq c (v c) := by
  choose v h using fun c => T.exists_rel (c := c) A.mono.seq (H_hull _)
  refine ⟨⟨⟨v, fun c c' => (h _).unique ?_⟩, fun a c => (h _).unique ?_⟩, h⟩
  · obtain ⟨b, e, e'⟩ := h c
    obtain ⟨b', e₁, e₁'⟩ := h c'
    exact ⟨b + b', by rw [map_add, e, e₁], by rw [map_add, map_add, e', e₁']⟩
  · obtain ⟨b, e, e'⟩ := h c
    exact ⟨a • b, by rw [map_smul, e], by rw [map_smulₛₗ, map_smul, e']⟩

def succ : Trans f τ L (i + 1) (n + 1) where
  app A := (T.exists_succ A).choose
  natural {A B} p c := ((T.exists_succ B).choose_spec _).unique <|
    ((T.exists_succ A).choose_spec c).map B.mono.seq p p.hull p.hull_η (A.η.exists_coker _ p _ p.hull_η)

theorem succ_δ (S : Seq A) (b : X.H i S.C.M) : T.succ.app A (S.E.δ i b) = S.F.δ n (T.app S.C b) :=
  (Rel.hull ⟨b, rfl, rfl⟩ ((T.exists_succ A).choose_spec _)).symm

end Trans

variable {M N : Type} [AddCommGroup M] [Module X.A M] [AddCommGroup N] [Module Y.A N]

theorem Covers.eq {ι : Type} {s : ι → X.A} (h : Covers s) {c d : X.H 0 M} (e : ∀ j, ∃ n : ℕ, s j ^ n • c = s j ^ n • d) : c = d :=
  sub_eq_zero.1 <| (X.torsion_H M).le <| h.mem_torsion (by simpa only [smul_sub, sub_eq_zero] using e)

theorem sec_ext {u v : X.H 0 M →ₛₗ[f.ring] Y.H 0 N} (e : ∀ m, u (X.toH M m) = v (X.toH M m)) : u = v :=
  LinearMap.ext fun c => ((covers X).map f).eq fun j => by
    obtain ⟨n, m, h⟩ := exists_toH_eq_pow_smul (Ideal.le_radical (gen_mem j)) c
    exact ⟨n, by simpa [h] using e m⟩

theorem exists_sec (u : M →ₛₗ[f.ring] N) : ∃ v : X.H 0 M →ₛₗ[f.ring] Y.H 0 N, ∀ m, v (X.toH M m) = Y.toH N (u m) := by
  let := Module.compHom (Y.H 0 N) f.ring
  have sm (a : X.A) (d : Y.H 0 N) : a • d = f.ring a • d := rfl
  have inj : Injective (X.toH (Y.H 0 N)) := (injective_iff_map_eq_zero _).2 fun d z => ((covers X).map f).eq fun j => by
    simpa [sm] using toH_eq_zero.1 z _ (gen_mem j)
  have surj : Surjective (X.toH (Y.H 0 N)) := fun c => by
    choose n d h using fun j => exists_toH_eq_pow_smul (Ideal.le_radical (gen_mem j)) c
    obtain ⟨b, hb⟩ := exists_glue _ (((covers X).pow n).map f) d fun i j => inj (by simp only [← sm, map_smul, h]; rw [smul_comm])
    exact ⟨b, (covers X).eq fun j => ⟨n j, by rw [← h, ← map_smul, sm, hb]⟩⟩
  let g : M →ₗ[X.A] Y.H 0 N := ⟨⟨fun m => Y.toH N (u m), by simp⟩, fun c m => by simp [sm]⟩
  let v := (LinearEquiv.ofBijective _ ⟨inj, surj⟩).symm.toLinearMap ∘ₗ X.mapH 0 g
  exact ⟨⟨v.toAddHom, v.map_smul⟩, fun m => (LinearEquiv.symm_apply_eq _).2 (mapH_toH g m)⟩

def sec (u : M →ₛₗ[f.ring] N) : X.H 0 M →ₛₗ[f.ring] Y.H 0 N := (exists_sec u).choose

@[simp] theorem sec_toH (u : M →ₛₗ[f.ring] N) (m : M) : sec u (X.toH M m) = Y.toH N (u m) := (exists_sec u).choose_spec m

variable (f) in
def pull : ∀ i, Trans f (.id Y.A) Y.A i i
  | 0 => ⟨fun A => sec (A.u 1), fun {A B} p => LinearMap.congr_fun <|
      sec_ext (u := (sec (B.u 1)).comp (X.mapH 0 p.l)) (v := (Y.mapH 0 p.r).comp (sec (A.u 1))) fun m => by simp [p.comm]⟩
  | i + 1 => (pull i).succ

abbrev arr (u : M →ₛₗ[f.ring] N) : Arr f (.id Y.A) Y.A := ⟨M, N, .toSpanSingleton _ _ u⟩

end RamanujanBound.Variety.Shift

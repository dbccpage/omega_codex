import Gln.GaussianModel.SteinbergForms.Variety.Copies.Isomorphisms

noncomputable section

namespace SteinbergForms

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset SteinbergForms.Frame

variable {Ω Ω' Ω'' : Lin} [Tensor Ω] [Tensor Ω'] [Tensor Ω''] {G : DimGroup} {P P' P'' A I ι κ α : Type}
  [MulAction G P] [MulAction G P'] [MulAction G P''] [Finite ι] [Finite κ] [Finite α] {ψ : Cell G} {t : Width}

theorem Width.Pos.smul_mul_le {a w : Width} {c : ℝ} (p : t.Pos) : c • (t * a) ≤ t * w ↔ c • a ≤ w :=
  forall_congr' fun i => by simp [mul_left_comm c, p i]

namespace Frames

structure IsFamily (S : Frames Ω G P) (T : I → Frame Ω G P) : Prop where
  mem (i) : T i ∈ S.frames
  sites : Pairwise fun i j => Disjoint (T i).sites (T j).sites

section

variable {S : Frames Ω G P} {T T' : Frame Ω G P} {L : I → Frame Ω G P}

theorem IsFamily.single (m : T ∈ S.frames) : S.IsFamily fun _ : Unit => T := ⟨fun _ => m, Subsingleton.pairwise⟩

theorem IsFamily.pair (m : T ∈ S.frames) (m' : T' ∈ S.frames) (d : Disjoint T.sites T'.sites) : S.IsFamily ![T, T'] :=
  ⟨Fin.forall_fin_two.2 ⟨m, m'⟩, by simp [Pairwise, Fin.forall_fin_two, d, d.symm]⟩

theorem IsFamily.cons (f : S.IsFamily L) (m : T ∈ S.frames) (d : ∀ i, Disjoint T.sites (L i).sites) : S.IsFamily (Option.elim' T L) :=
  ⟨Option.forall.2 ⟨m, f.mem⟩, fun
    | none, none, n => (n rfl).elim | none, some i, _ => d i | some i, none, _ => (d i).symm | some _, some _, n => f.sites (by simpa using n)⟩

theorem IsStar.isFamily [Fintype I] {α} (s : S.IsStar T L α) : S.IsFamily (Option.elim' T L) := .cons ⟨fun i => (s.fits i).mem, s.leaves⟩ s.mem s.root

end

variable [Complete Ω] [Complete Ω'] [Complete Ω''] [Fintype I] {J : Type} {E : J → Lin} [∀ j, Tensor (E j)] [∀ j, Complete (E j)] {Z : J → Type}
  [∀ j, MulAction G (Z j)]

structure Mirror (R : Frames Ω' G P') (S : ∀ j, Variety (E j) G (Z j)) (U : I → Frame Ω' G P') where
  filter : Filter J
  scale : J → Width
  frame (j) : I → Frame (E j) G (Z j)
  Parallel {ι : Type} [Finite ι] (X : ∀ j, (E j).Sub ι) (Y : Ω'.Sub ι) : Prop
  neBot : filter.NeBot := by infer_instance
  bound_eq (j) : R.bound = (S j).bound
  nhd_eq (j) : R.nhd = (S j).nhd
  pos (j) : (scale j).Pos
  mem (j i) : frame j i ∈ (S j).frames
  width (j i) : (frame j i).width = scale j * (U i).width
  sites (j) : Pairwise fun i k => Disjoint (frame j i).sites (frame j k).sites
  top {ι : Type} [Finite ι] : Parallel (ι := ι) (fun _ => ⊤) ⊤
  space (i) : Parallel (fun j => (frame j i).space) (U i).space
  D {i k} {ψ : Cell G} : i ≠ k → R.bound • ψ.peak ≤ (U i).width → R.bound • ψ.peak ≤ (U k).width →
    Parallel (fun j => (frame j i).D (frame j k) (scale j • ψ)) ((U i).D (U k) ψ)
  inf {ι : Type} [Finite ι] {X X' : ∀ j, (E j).Sub ι} {Y Y'} : Parallel X Y → Parallel X' Y' → Parallel (fun j => X j ⊓ X' j) (Y ⊓ Y')
  map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X : ∀ j, (E j).Sub ι} {Y : Ω'.Sub ι} : Parallel X Y → Parallel (fun j => (X j).map f) (Y.map f)
  comap {ι κ : Type} [Finite ι] [Finite κ] (f : Mat κ ι) {X : ∀ j, (E j).Sub ι} {Y : Ω'.Sub ι} : Parallel X Y →
    Parallel (fun j => (X j).comap f) (Y.comap f)
  tendsto_rk_inf {ι : Type} [Finite ι] {X : ∀ j, (E j).Sub ι} {Y} : Parallel X Y → Tendsto
    (fun j => rk (X j ⊓ (joint (frame j)).pow ι) / ∏ i, ((frame j i).unit * G.vol (scale j))) filter (𝓝 (rk (Y ⊓ (joint U).pow ι) / ∏ i, (U i).unit))

namespace Mirror

attribute [instance] neBot

variable {R : Frames Ω' G P'} {S : ∀ j, Variety (E j) G (Z j)} {U : I → Frame Ω' G P'} (M : R.Mirror S U) {X X' : ∀ j, (E j).Sub ι} {Y Y' : Ω'.Sub ι} {i k : I}
  {B B' : Frame Ω' G P'} {x : ∀ j, Z j} {y : P'} {c : J → ℝ} {c' : ℝ}

def IsMirrorPoint (x : ∀ j, Z j) (y : P') : Prop := ∀ i ψ, M.Parallel (fun j => (M.frame j i).K (x j) (M.scale j • ψ)) ((U i).K y ψ)

theorem isFamily (j) : (S j).IsFamily (M.frame j) := ⟨M.mem j, M.sites j⟩

theorem smul_peak_le (j i) (w : c' • ψ.peak ≤ (U i).width) : c' • (M.scale j • ψ).peak ≤ (M.frame j i).width := by
  rwa [M.width, Cell.peak_scale (M.pos j), (M.pos j).smul_mul_le]

theorem fits (j i) (f : R.Fits (U i) ψ) : (S j).Fits (M.frame j i) (M.scale j • ψ) :=
  ⟨M.mem j i, (Cell.supp_scale_subset ..).trans (M.nhd_eq j ▸ f.small), M.smul_peak_le j i (M.bound_eq j ▸ f.wide)⟩

theorem isStar {α : I → Cell G} (M : R.Mirror S (Option.elim' B U)) (j) (s : R.IsStar B U α) :
    (S j).IsStar (M.frame j none) (fun i => M.frame j (some i)) (M.scale j • α ·) :=
  ⟨M.mem j _, by simp only [Cell.peak_scale (M.pos j), ← mul_sum, M.width, (M.pos j).smul_mul_le, ← M.bound_eq j]; exact s.wide,
    fun i => M.fits j (some i) (s.fits i), fun _ => M.sites j nofun, fun _ _ n => M.sites j (by simpa)⟩

theorem bot : M.Parallel (ι := ι) (fun _ => ⊥) ⊥ := by simpa only [map_zero_mat] using M.map (0 : Mat ι ι) M.top

theorem prod {X' : ∀ j, (E j).Sub κ} {Y'} (h : M.Parallel X Y) (k : M.Parallel X' Y') : M.Parallel (fun j => (X j).prod (X' j)) (Y.prod Y') :=
  M.inf (M.comap _ h) (M.comap _ k)

theorem sup (h : M.Parallel X Y) (k : M.Parallel X' Y') : M.Parallel (fun j => X j ⊔ X' j) (Y ⊔ Y') := by
  simp only [Lin.Sub.sup_eq_map]; exact M.map _ (M.prod h k)

theorem finsetInf {β : Type*} {s : Finset β} {X : ∀ j, β → (E j).Sub ι} {Y : β → Ω'.Sub ι} (h : ∀ a ∈ s, M.Parallel (X · a) (Y a)) :
    M.Parallel (fun j => s.inf (X j)) (s.inf Y) := by
  induction s using cons_induction with
  | empty => exact M.top
  | cons a s _ ih => rw [forall_mem_cons] at h; simpa only [inf_cons] using M.inf h.1 (ih h.2)

theorem finsetSup {β : Type*} {s : Finset β} {X : ∀ j, β → (E j).Sub ι} {Y : β → Ω'.Sub ι} (h : ∀ a ∈ s, M.Parallel (X · a) (Y a)) :
    M.Parallel (fun j => s.sup (X j)) (s.sup Y) := by
  induction s using cons_induction with
  | empty => exact M.bot
  | cons a s _ ih => rw [forall_mem_cons] at h; simpa only [sup_cons] using M.sup h.1 (ih h.2)

theorem inter {X : ∀ j, α → (E j).Sub ι} {Y : α → Ω'.Sub ι} (h : ∀ a, M.Parallel (X · a) (Y a)) : M.Parallel (fun j => .inter (X j)) (.inter Y) :=
  M.finsetInf fun a _ => h a

theorem pi {X : ∀ j, α → (E j).Sub ι} {Y : α → Ω'.Sub ι} (h : ∀ a, M.Parallel (X · a) (Y a)) : M.Parallel (fun j => .pi (X j)) (.pi Y) :=
  M.inter fun a => M.comap _ (h a)

theorem sigma {ι : α → Type} [∀ a, Finite (ι a)] {X : ∀ j, ∀ a, (E j).Sub (ι a)} {Y : ∀ a, Ω'.Sub (ι a)} (h : ∀ a, M.Parallel (X · a) (Y a)) :
    M.Parallel (fun j => .sigma (X j)) (.sigma Y) := M.inter fun a => M.comap _ (h a)

theorem reindex (h : M.Parallel X Y) (e : ι ≃ κ) : M.Parallel (fun j => (X j).reindex e) (Y.reindex e) := M.comap _ h

theorem left (h : M.Parallel X Y) : M.Parallel (fun j => (X j).left κ) (Y.left κ) := M.inter fun _ => M.comap _ h

theorem right (h : M.Parallel X Y) : M.Parallel (fun j => (X j).right κ) (Y.right κ) := M.pi fun _ => h

theorem pow {X : ∀ j, (E j).Sub Unit} {Y : Ω'.Sub Unit} (h : M.Parallel X Y) : M.Parallel (fun j => (X j).pow κ) (Y.pow κ) := M.inter fun _ => M.comap _ h

theorem tens {X' : ∀ j, (E j).Sub κ} {Y'} (h : M.Parallel X Y) (k : M.Parallel X' Y') : M.Parallel (fun j => (X j).tens (X' j)) (Y.tens Y') :=
  M.inf (M.left h) (M.right k)

theorem relImage {Θ : ∀ j, (E j).Sub (ι ⊕ κ)} {Ψ} (h : M.Parallel Θ Ψ) (k : M.Parallel X Y) : M.Parallel (fun j => (Θ j).relImage (X j)) (Ψ.relImage Y) :=
  M.map _ (M.inf (M.comap _ k) h)

theorem relPreimage {Θ : ∀ j, (E j).Sub (κ ⊕ ι)} {Ψ} (h : M.Parallel Θ Ψ) (k : M.Parallel X Y) :
    M.Parallel (fun j => (Θ j).relPreimage (X j)) (Ψ.relPreimage Y) := M.map _ (M.inf (M.comap _ k) h)

theorem space_of_eq (e : U i = B) : M.Parallel (fun j => (M.frame j i).space) B.space := e ▸ M.space i

theorem K_of_eq (e : U i = B) (p : M.IsMirrorPoint x y) : M.Parallel (fun j => (M.frame j i).K (x j) (M.scale j • ψ)) (B.K y ψ) := e ▸ p i ψ

theorem box_of_eq {φ : Cell G} (e : U i = B) (e' : U k = B') (p : M.IsMirrorPoint x y) :
    M.Parallel (fun j => (M.frame j i).box (M.frame j k) (x j) (M.scale j • ψ) (M.scale j • φ)) (B.box B' y ψ φ) :=
  e ▸ e' ▸ M.sup (M.inf (p ..) (M.space k)) (M.inf (M.space i) (p ..))

theorem D_of_eq (e : U i = B) (e' : U k = B') : i ≠ k → R.bound • ψ.peak ≤ B.width → R.bound • ψ.peak ≤ B'.width →
    M.Parallel (fun j => (M.frame j i).D (M.frame j k) (M.scale j • ψ)) (B.D B' ψ) := e ▸ e' ▸ M.D

macro (priority := high) "parallel_expr" : tactic => `(tactic| repeat' first
  | with_reducible first
    | assumption | (refine Fits.wide ?_; apply_assumption; done) | apply Mirror.top | apply Mirror.bot | apply Mirror.inf | apply Mirror.sup
    | apply Mirror.map | apply Mirror.comap | apply Mirror.prod | apply Mirror.reindex | apply Mirror.left | apply Mirror.right | apply Mirror.pow
    | apply Mirror.tens | apply Mirror.relImage | apply Mirror.relPreimage | (apply Mirror.pi; intro) | (apply Mirror.sigma; intro)
    | (apply Mirror.inter; intro) | (apply Mirror.finsetInf; intro _ _) | (apply Mirror.finsetSup; intro _ _) | (apply_assumption; done)
  | ((with_reducible first | apply Mirror.space_of_eq | apply Mirror.K_of_eq); rfl)
  | ((with_reducible apply Mirror.box_of_eq); rfl; rfl)
  | ((with_reducible apply Mirror.D_of_eq); rfl; rfl; try solve | decide | simp))

theorem tendsto_excess_inf (p : M.Parallel X Y) (q : M.Parallel X' Y') :
    Tendsto (fun j => exc (X j ⊓ (joint (M.frame j)).pow ι) (X' j) / ∏ i, ((M.frame j i).unit * G.vol (M.scale j))) M.filter
      (𝓝 (exc (Y ⊓ (joint U).pow ι) Y' / ∏ i, (U i).unit)) := by
  simpa only [GaussianFoundations.excess_eq_rank_sub_rank_inf₂, sub_div, inf_right_comm _ Y', inf_right_comm _ (X' _)] using (M.tendsto_rk_inf p).sub (M.tendsto_rk_inf (M.inf p q))

theorem units_pos (j) : 0 < ∏ i, ((M.frame j i).unit * G.vol (M.scale j)) := prod_pos fun _ _ => mul_pos (unit_pos _) (G.vol_pos (M.pos j))

theorem excess_le_of_parallel (k : ∀ j, exc (X j) (X' j) ≤ c j) (l : Y ≤ (joint U).pow ι)
    (e : ∀ j, c j * ∏ i, (U i).unit = c' * ∏ i, ((M.frame j i).unit * G.vol (M.scale j))) (p : M.Parallel X Y := by parallel_expr)
    (q : M.Parallel X' Y' := by parallel_expr) : exc Y Y' ≤ c' := by
  have u : 0 < ∏ i, (U i).unit := prod_pos fun _ _ => unit_pos _
  rw [← div_le_div_iff_of_pos_right u, ← inf_eq_left.2 l]
  refine le_of_tendsto' (M.tendsto_excess_inf p q) fun j => ?_
  rw [div_le_div_iff₀ (M.units_pos j) u, ← e]
  exact mul_le_mul_of_nonneg_right ((excess_mono₃ inf_le_left le_rfl).trans (k j)) u.le

theorem le_excess_of_parallel (k : ∀ j, c j ≤ exc (X j) (X' j)) (l : ∀ j, X j ≤ (joint (M.frame j)).pow ι)
    (e : ∀ j, c j * ∏ i, (U i).unit = c' * ∏ i, ((M.frame j i).unit * G.vol (M.scale j))) (p : M.Parallel X Y := by parallel_expr)
    (q : M.Parallel X' Y' := by parallel_expr) : c' ≤ exc Y Y' := by
  have u : 0 < ∏ i, (U i).unit := prod_pos fun _ _ => unit_pos _
  refine ((div_le_div_iff_of_pos_right u).1 (ge_of_tendsto' (M.tendsto_excess_inf p q) fun j => ?_)).trans (excess_mono₃ inf_le_left le_rfl)
  rw [div_le_div_iff₀ u (M.units_pos j), ← e, inf_eq_left.2 (l j)]
  exact mul_le_mul_of_nonneg_right (k j) u.le

theorem rk_le (k : ∀ j, rk (X j) ≤ c j) (l : Y ≤ (joint U).pow ι)
    (e : ∀ j, c j * ∏ i, (U i).unit = c' * ∏ i, ((M.frame j i).unit * G.vol (M.scale j))) (p : M.Parallel X Y := by parallel_expr) : rk Y ≤ c' := by
  simp only [← excess_bot₂] at k ⊢; exact M.excess_le_of_parallel k l e

theorem le (k : ∀ j, X j ≤ X' j) (l : Y ≤ (joint U).pow ι) (p : M.Parallel X Y := by parallel_expr) (q : M.Parallel X' Y' := by parallel_expr) :
    Y ≤ Y' := excess_eq_zero₂.1 ((exc_nonneg ..).antisymm' (M.excess_le_of_parallel (fun j => (excess_eq_zero₂.2 (k j)).le) l (by simp)))

variable {S₀ : Variety Ω G P} {J' : J → Type} (N : ∀ j, (S j).Mirror (fun _ : J' j => S₀) (M.frame j))

def comp : R.Mirror (fun _ : Σ j, J' j => S₀) U where
  filter := M.filter.bind fun j => (N j).filter.map (.mk j)
  scale j := (N j.1).scale j.2 * M.scale j.1
  frame j := (N j.1).frame j.2
  Parallel X Z := ∃ Y, M.Parallel Y Z ∧ ∀ j, (N j).Parallel (X ⟨j, ·⟩) (Y j)
  neBot := forall_mem_nonempty_iff_neBot.1 fun _ h => have ⟨j, h⟩ := nonempty_of_mem (mem_bind'.1 h)
    nonempty_of_mem (f := (N j).filter.map (Sigma.mk j)) h
  bound_eq j := (M.bound_eq j.1).trans ((N j.1).bound_eq j.2)
  nhd_eq j := (M.nhd_eq j.1).trans ((N j.1).nhd_eq j.2)
  pos j := ((N j.1).pos j.2).mul (M.pos _)
  mem j := (N j.1).mem j.2
  width j i := by rw [Mirror.width, M.width, mul_assoc]
  sites j := (N j.1).sites j.2
  top := ⟨_, M.top, fun j => (N j).top⟩
  space i := ⟨_, M.space i, fun j => (N j).space i⟩
  D n a b := ⟨_, M.D n a b, fun j => by
    rw [M.bound_eq j] at a b
    simpa only [Cell.scale_scale ((N j).pos _)] using (N j).D n (M.smul_peak_le j _ a) (M.smul_peak_le j _ b)⟩
  inf := fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, M.inf a c, fun j => (N j).inf (b j) (d j)⟩
  map f _ _ := fun ⟨_, a, b⟩ => ⟨_, M.map f a, fun j => (N j).map f (b j)⟩
  comap f _ _ := fun ⟨_, a, b⟩ => ⟨_, M.comap f a, fun j => (N j).comap f (b j)⟩
  tendsto_rk_inf := fun ⟨_, a, b⟩ => tendsto_nhds.2 fun s o m => mem_bind'.2 <| ((M.tendsto_rk_inf a).eventually_mem (o.mem_nhds m)).mono fun j m => by
    have := ((N j).tendsto_rk_inf (b j)).div_const (∏ _ : I, G.vol (M.scale j))
    simp only [div_div, ← prod_mul_distrib, mul_assoc, ← G.vol_mul] at this
    exact this (o.mem_nhds m)

variable {M N} in
theorem IsMirrorPoint.comp {x : (Σ j, J' j) → P} {y z} (p : M.IsMirrorPoint y z) (q : ∀ j, (N j).IsMirrorPoint (x ⟨j, ·⟩) (y j)) : (M.comp N).IsMirrorPoint x z := fun i ψ =>
  ⟨_, p i ψ, fun j => by have := q j i (M.scale j • ψ); simp only [Cell.scale_scale ((N j).pos _)] at this; exact this⟩

structure Points (x : A → ∀ j, Z j) (y : A → P') (all : Prop) : Prop where
  exists_lim : ∀ x, ∃ y, M.IsMirrorPoint x y
  exists_net : all → ∀ y, ∃ x, M.IsMirrorPoint x y
  named (a) : M.IsMirrorPoint (x a) (y a)

end Mirror

structure LimitOf (R : Frames Ω' G P') (S : Variety Ω G P) (pt : P → P') (all : Prop := False) : Prop where
  exists_mirror {I : Type} [Fintype I] {U : I → Frame Ω' G P'} : R.IsFamily U → ∃ (J : Type) (M : R.Mirror (fun _ : J => S) U), M.Points (fun x _ => x) pt all

variable {R : Frames Ω'' G P''} {S : Variety Ω G P} {all : Prop}

theorem Mirror.Points.trans {S' : ∀ j, Variety (E j) G (Z j)} {U : I → Frame Ω'' G P''} {M : R.Mirror S' U} {f : ∀ j, P → Z j} {g}
    (k : M.Points (fun x j => f j x) g all) (h : ∀ j, (S' j).LimitOf S (f j) all) :
    ∃ (J : Type) (M : R.Mirror (fun _ : J => S) U), M.Points (fun x _ => x) g all := by
  choose J' N n using fun j => (h j).exists_mirror (M.isFamily j)
  refine ⟨_, M.comp N, fun x => ?_, fun a z => ?_, fun x => (k.named x).comp fun j => (n j).named x⟩
  · choose y q using fun j => (n j).exists_lim (x ⟨j, ·⟩)
    exact (k.exists_lim y).imp fun _ p => p.comp q
  · obtain ⟨y, p⟩ := k.exists_net a z
    choose x q using fun j => (n j).exists_net a (y j)
    exact ⟨fun j => x j.1 j.2, p.comp q⟩

namespace LimitOf

variable {S' : Variety Ω' G P'} {f : P → P'} {g : P' → P''} (k : R.LimitOf S' g all)
include k

theorem mono {all'} (l : all' → all) : R.LimitOf S' g all' := ⟨fun u => have ⟨_, M, a, b, c⟩ := k.exists_mirror u; ⟨_, M, a, b ∘ l, c⟩⟩

theorem trans (h : S'.LimitOf S f all) : R.LimitOf S (g ∘ f) all :=
  ⟨fun u => have ⟨_, _, a, b, c⟩ := k.exists_mirror u; Mirror.Points.trans ⟨a, b, fun x => c (f x)⟩ fun _ => h⟩

theorem bound_eq : R.bound = S'.bound := have ⟨_, M, _⟩ := k.exists_mirror (U := Empty.elim) ⟨nofun, nofun⟩; (nonempty_of_neBot M.filter).elim M.bound_eq

theorem nhd_eq : R.nhd = S'.nhd := have ⟨_, M, _⟩ := k.exists_mirror (U := Empty.elim) ⟨nofun, nofun⟩; (nonempty_of_neBot M.filter).elim M.nhd_eq

end LimitOf

end Frames

namespace Variety

variable [Complete Ω] [Complete Ω'] [Complete Ω''] {x : A → P} {y : A → P'} {z : A → P''} {S : Variety Ω G P} {S' : Variety Ω' G P'}
  {S'' : Variety Ω'' G P''}

structure LikeAt (S' : Variety Ω' G P') (S : Variety Ω G P) (y : A → P') (x : A → P) : Prop where
  exists_mirror {I : Type} [Fintype I] {U : I → Frame Ω' G P'} : S'.IsFamily U →
    ∃ (J : Type) (M : S'.Mirror (fun _ : J => S) U), ∀ a, M.IsMirrorPoint (fun _ => x a) (y a)

abbrev Like (S' : Variety Ω' G P') (S : Variety Ω G P) : Prop := S'.LikeAt S Empty.elim Empty.elim

namespace LikeAt

variable (k : S''.LikeAt S' z y) (h : S'.LikeAt S y x)
include h

theorem bound_eq : S'.bound = S.bound := have ⟨_, M, _⟩ := h.exists_mirror (U := Empty.elim) ⟨nofun, nofun⟩; (nonempty_of_neBot M.filter).elim M.bound_eq

theorem nhd_eq : S'.nhd = S.nhd := have ⟨_, M, _⟩ := h.exists_mirror (U := Empty.elim) ⟨nofun, nofun⟩; (nonempty_of_neBot M.filter).elim M.nhd_eq

include k in
theorem trans : S''.LikeAt S z x := ⟨fun u => by
  obtain ⟨_, M, p⟩ := k.exists_mirror u
  choose J N q using fun j => h.exists_mirror (M.isFamily j)
  exact ⟨_, M.comp N, fun a => (p a).comp (q · a)⟩⟩

theorem comp {A' : Type} (c : A' → A) : S'.LikeAt S (y ∘ c) (x ∘ c) := ⟨fun u => have ⟨_, M, p⟩ := h.exists_mirror u; ⟨_, M, fun _ => p _⟩⟩

theorem like : S'.Like S := ⟨fun u => have ⟨_, M, _⟩ := h.exists_mirror u; ⟨_, M, nofun⟩⟩

end LikeAt

theorem Like.trans (k : S''.Like S') (h : S'.Like S) : S''.Like S := LikeAt.trans k h

theorem _root_.SteinbergForms.Frames.LimitOf.likeAt {pt all} (h : S'.LimitOf S pt all) (x : A → P) : S'.LikeAt S (pt ∘ x) x :=
  ⟨fun u => have ⟨_, M, p⟩ := h.exists_mirror u; ⟨_, M, fun _ => p.named _⟩⟩

theorem _root_.SteinbergForms.Frames.LimitOf.like {pt all} (h : S'.LimitOf S pt all) : S'.Like S := (h.likeAt id).like

end Variety

end SteinbergForms

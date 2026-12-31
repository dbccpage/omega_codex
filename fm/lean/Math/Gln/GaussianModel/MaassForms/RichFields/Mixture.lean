import Gln.GaussianModel.Foundations.Galois.Label.Haar
import Gln.GaussianModel.Foundations.Sites.PermutationStableClasses
import Gln.GaussianModel.Foundations.Fibres.Point

noncomputable section
namespace Maass
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Finset
variable {L L' : Lin} {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {α β γ : Type*} [Fintype α] [Fintype β] {S T : Set Site}

structure Partition (L : Lin) [Ranked L] (α : Type*) [Fintype α] where
  event : α → L.Sub Unit
  sup_eq : univ.sup event = ⊤
  sum_rk : ∑ a, rk (event a) = 1

namespace Partition
attribute [simp] sup_eq sum_rk

section Ranked
variable [Ranked L] [Ranked L']

instance : CoeFun (Partition L α) fun _ => α → L.Sub Unit := ⟨event⟩

@[ext] theorem ext {Q R : Partition L α} (h : ∀ a, Q a = R a) : Q = R := by cases Q; cases R; congr; exact funext h

variable (Q : Partition L α) {X Y : α → L.Sub ι} {Z : L.Sub ι} {P : Class L}

def In (P : Class L) : Prop := ∀ a, P (Q a)

def mix (X : α → L.Sub ι) : L.Sub ι := univ.sup fun a => X a ⊓ (Q a).pow ι

def image (φ : Emb L L') : Partition L' α := ⟨fun a => φ (Q a), by rw [← φ.map_finsetSup]; simp, by simp⟩

@[simp] theorem image_apply (φ : Emb L L') (a) : Q.image φ a = φ (Q a) := rfl

theorem exists_ne_bot : ∃ a, Q a ≠ ⊥ := by
  by_contra! h
  simpa [h, rk_bot] using Q.sum_rk

theorem rk_sup (s : Finset α) : rk (s.sup Q) = ∑ a ∈ s, rk (Q a) := by
  classical
  have l (s : Finset α) : rk (s.sup Q) ≤ ∑ a ∈ s, rk (Q a) := by
    induction s using Finset.cons_induction with
    | empty => simp [rk_bot]
    | cons a s _ h => rw [sup_cons, sum_cons]; linarith [rk_sup_le (Q a) (s.sup Q)]
  have := rk_sup_le (s.sup Q) (sᶜ.sup Q)
  rw [← sup_union, union_compl, Q.sup_eq, rk_top, Nat.card_unique, Nat.cast_one] at this
  linarith [l s, l sᶜ, sum_add_sum_compl s fun a => rk (Q a), Q.sum_rk]

theorem disjoint_sup {s t : Finset α} (d : Disjoint s t) : Disjoint (s.sup Q) (t.sup Q) := by
  classical
  have := rk_sup_add_inf (s.sup Q) (t.sup Q)
  rw [← sup_union, Q.rk_sup, Q.rk_sup, Q.rk_sup, sum_union d] at this
  simpa [disjoint_iff] using this

protected theorem disjoint {a b : α} (n : a ≠ b) : Disjoint (Q a) (Q b) := by
  simpa using Q.disjoint_sup (disjoint_singleton.2 n)

theorem mix_le_iff' : Q.mix X ≤ Z ↔ ∀ a, X a ⊓ (Q a).pow ι ≤ Z := by simp [mix]
theorem inf_le_mix (X : α → L.Sub ι) (a) : X a ⊓ (Q a).pow ι ≤ Q.mix X := Q.mix_le_iff'.1 le_rfl a
theorem mix_unit (X : α → L.Sub Unit) : Q.mix X = univ.sup fun a => X a ⊓ Q a := by simp [mix]

@[simp] theorem mix_top : (Q.mix fun _ => (⊤ : L.Sub ι)) = ⊤ := by simp [mix, ← pow_finsetSup]
@[simp] theorem mix_bot : (Q.mix fun _ => (⊥ : L.Sub ι)) = ⊥ := by simp [mix]

theorem mix_le_mix (h : ∀ a, Q a ≠ ⊥ → X a ≤ Y a) : Q.mix X ≤ Q.mix Y := sup_mono_fun fun a _ => by
  by_cases e : Q a = ⊥
  · simp [e]
  · exact inf_le_inf_right _ (h a e)

@[gcongr] theorem mix_mono (h : ∀ a, X a ≤ Y a) : Q.mix X ≤ Q.mix Y := Q.mix_le_mix fun a _ => h a
theorem mix_congr (h : ∀ a, Q a ≠ ⊥ → X a = Y a) : Q.mix X = Q.mix Y :=
  (Q.mix_le_mix fun a n => (h a n).le).antisymm (Q.mix_le_mix fun a n => (h a n).ge)

theorem exists_sum (x : ι → L.M) : ∃ y : α → ι → L.M, (∀ a, y a ∈ (Q a).pow ι) ∧ ∑ a, y a = x :=
  mem_finsetSup.1 (by simp [← pow_finsetSup])

theorem eq_zero_of_sum {y : α → ι → L.M} (h : ∀ a, y a ∈ (Q a).pow ι) (e : ∑ a, y a = 0) (a) : y a = 0 := by
  classical
  have d := (Q.disjoint_sup (s := {a}) (t := univ.erase a) (by simp)).eq_bot
  rw [← Lin.Sub.mem_bot (L := L), ← pow_bot, ← d, pow_inf, sup_singleton, pow_finsetSup]
  rw [← add_sum_erase _ _ (mem_univ a)] at e
  exact Lin.Sub.mem_inf.2 ⟨h a, eq_neg_of_add_eq_zero_left e ▸ neg_mem (mem_finsetSup.2 ⟨y, h, rfl⟩)⟩

theorem sum_mem_mix {y : α → ι → L.M} (h : ∀ a, y a ∈ (Q a).pow ι) : ∑ a, y a ∈ Q.mix X ↔ ∀ a, y a ∈ X a := by
  refine ⟨fun m a => ?_, fun m => mem_finsetSup.2 ⟨y, fun a => ⟨m a, h a⟩, rfl⟩⟩
  obtain ⟨z, m, e⟩ := mem_finsetSup.1 m
  have := Q.eq_zero_of_sum (y := fun a => z a - y a) (fun a => sub_mem (Lin.Sub.mem_inf.1 (m a)).2 (h a)) (by simp [e]) a
  exact sub_eq_zero.1 this ▸ (m a).1

theorem mix_inf (X Y : α → L.Sub ι) : (Q.mix fun a => X a ⊓ Y a) = Q.mix X ⊓ Q.mix Y := by
  ext x; obtain ⟨y, h, rfl⟩ := Q.exists_sum x
  simp only [Lin.Sub.mem_inf, Q.sum_mem_mix h, forall_and]

theorem mix_comap (f : Mat κ ι) (X : α → L.Sub ι) : (Q.mix fun a => (X a).comap f) = (Q.mix X).comap f := by
  ext x; obtain ⟨y, h, rfl⟩ := Q.exists_sum x
  rw [Q.sum_mem_mix h, Lin.Sub.mem_comap, map_sum, Q.sum_mem_mix fun a => pow_le_comap _ f (h a)]; rfl

theorem mix_finsetInf (s : Finset γ) (X : α → γ → L.Sub ι) : (Q.mix fun a => s.inf (X a)) = s.inf fun c => Q.mix (X · c) := by
  induction s using Finset.cons_induction <;> simp [mix_inf, *]

theorem mix_inter (X : α → μ → L.Sub ι) : (Q.mix fun a => inter (X a)) = inter fun c => Q.mix (X · c) := Q.mix_finsetInf ..
theorem mix_prod (X : α → L.Sub ι) (Y : α → L.Sub κ) : (Q.mix fun a => (X a).prod (Y a)) = (Q.mix X).prod (Q.mix Y) := by
  simp only [Lin.Sub.prod, mix_inf, mix_comap]
theorem mix_pi (X : α → μ → L.Sub ι) : (Q.mix fun a => .pi (X a)) = .pi fun c => Q.mix (X · c) := by
  simp only [Lin.Sub.pi, mix_inter, mix_comap]
theorem mix_sigma {ι : μ → Type} [∀ c, Finite (ι c)] (X : α → ∀ c, L.Sub (ι c)) :
    (Q.mix fun a => .sigma (X a)) = .sigma fun c => Q.mix (X · c) := by simp only [Lin.Sub.sigma, mix_inter, mix_comap]
theorem mix_reindex (e : ι ≃ κ) (X : α → L.Sub ι) : (Q.mix fun a => (X a).reindex e) = (Q.mix X).reindex e := Q.mix_comap ..
theorem mix_left (X : α → L.Sub ι) : (Q.mix fun a => (X a).left κ) = (Q.mix X).left κ := by simp only [left, mix_inter, mix_comap]
theorem mix_right (X : α → L.Sub ι) : (Q.mix fun a => (X a).right κ) = (Q.mix X).right κ := Q.mix_pi _
theorem mix_pow (X : α → L.Sub Unit) : (Q.mix fun a => (X a).pow κ) = (Q.mix X).pow κ := by
  simp only [Lin.Sub.pow, mix_inter, mix_comap]
theorem mix_tens (X : α → L.Sub ι) (Y : α → L.Sub κ) : (Q.mix fun a => (X a).tens (Y a)) = (Q.mix X).tens (Q.mix Y) := by
  simp only [tens, mix_inf, mix_left, mix_right]

theorem mix_single [DecidableEq α] (a) (Z : L.Sub ι) : (Q.mix fun b => if b = a then Z else ⊥) = Z ⊓ (Q a).pow ι :=
  le_antisymm (Q.mix_le_iff'.2 fun b => by split_ifs with e <;> simp [e]) (le_trans (by simp) (Q.inf_le_mix _ a))

@[simp] theorem mix_inf_event (X : α → L.Sub ι) (a) : Q.mix X ⊓ (Q a).pow ι = X a ⊓ (Q a).pow ι := by
  classical
  rw [← Q.mix_single a (X a), ← top_inf_eq ((Q a).pow ι), ← Q.mix_single, ← mix_inf]
  congr! 2 with b; split_ifs with e <;> simp [e]

@[simp] theorem mix_inf_event_unit (X : α → L.Sub Unit) (a) : Q.mix X ⊓ Q a = X a ⊓ Q a := by
  simpa only [pow_unit] using Q.mix_inf_event X a

theorem mix_mix (X : α → α → L.Sub ι) : (Q.mix fun a => Q.mix (X a)) = Q.mix fun a => X a a := sup_congr rfl fun _ _ => Q.mix_inf_event ..

@[fun_prop] theorem continuous_mix {U : Type*} [TopologicalSpace U] {X : U → α → L.Sub ι} (h : ∀ a, Continuous (X · a)) :
    Continuous fun t => Q.mix (X t) := Continuous.finset_sup_apply fun a _ => (h a).inf continuous_const

theorem tendsto_mix {l : Filter γ} {Y : γ → α → L.Sub ι} (h : ∀ a, l.Tendsto (Y · a) (nhds (X a))) :
    l.Tendsto (fun n => Q.mix (Y n)) (nhds (Q.mix X)) := .finset_sup_nhds_apply fun a _ => (h a).inf_nhds tendsto_const_nhds

theorem map_mix (φ : Emb L L') (X : α → L.Sub ι) : φ (Q.mix X) = (Q.image φ).mix fun a => φ (X a) := by simp [mix]

variable {Q}

theorem In.mono {P' : Class L} (h : Q.In P) (l : P ≤ P') : Q.In P' := fun a => l (h a)

theorem In.mix' (h : Q.In P) (x : ∀ a, Q a ≠ ⊥ → P (X a)) : P (Q.mix X) := P.finsetSup fun a _ => by
  by_cases e : Q a = ⊥
  · simpa [e] using P.bot
  · exact P.inf (x a e) (P.pow (h a))

protected theorem In.mix (h : Q.In P) (x : ∀ a, P (X a)) : P (Q.mix X) := h.mix' fun a _ => x a

end Ranked

section Sited
variable [Sited L] [Sited L'] (Q : Partition L α) {X : α → L.Sub ι} {Z : L.Sub ι} {g : Equiv.Perm Site} {C P : Class L}

def Off : Class L where
  Mem X := ∀ a, Indep X (Q a)
  top _ := .top_left
  inf h h' a := (h a).inf_left (h' a)
  map h a := (Apart _).map (h a)
  comap h a := (Apart _).comap (h a)

theorem exists_on : ∃ S : Set Site, S.Countable ∧ Q.In (On S) := exists_on_family fun a => Q a

def value (x : PPoint C P L') (h : Q.In C) : Partition L' α where
  event a := x (Q a)
  sup_eq := by
    have (s : Finset α) : (s.sup fun a => x (Q a)) = x (s.sup Q) := by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s _ e => rw [sup_cons, sup_cons, e, x.map_sup (h a) (C.finsetSup fun a _ => h a)]
    simp [this]
  sum_rk := by simp [x.rk_const (h _)]

@[simp] theorem value_apply (x : PPoint C P L') (h : Q.In C) (a) : Q.value x h a = x (Q a) := rfl

variable {Q}

theorem off_iff : Q.Off Z ↔ ∀ a, Indep Z (Q a) := .rfl
theorem In.off (o : Q.In (On S)) (h : On Sᶜ Z) : Q.Off Z := fun a => (On.indep_compl (o a) h).symm
theorem In.off_compl (o : Q.In (On Sᶜ)) (h : On S Z) : Q.Off Z := fun a => On.indep_compl h (o a)
theorem In.off_of_disjoint (o : Q.In (On T)) (d : Disjoint S T) (h : On S Z) : Q.Off Z := fun a => On.indep h (o a) d
theorem In.subset (o : Q.In (On S)) (l : S ⊆ T) : Q.In (On T) := fun a => On.mono (o a) l
theorem In.copy (o : Q.In (On S)) (g : Equiv.Perm Site) : (Q.image (perm g)).In (On (g '' S)) := fun a => On.image (o a) g
theorem In.emb (o : Q.In (On S)) (σ : SitedFieldEmbedding L L') : (Q.image σ.toEmb).In (On S) := fun a => σ.on (o a)
theorem In.perm_mem {F : SubField L} (h : Q.In F.toClass) (g) : (Q.image (perm g)).In F.toClass := fun a => F.perm_mem g (h a)
theorem In.fixed (o : Q.In (On S)) (e : ∀ s ∈ S, g s = s) : Q.image (perm g) = Q := ext fun a => On.fixed (o a) e
theorem off_copy (h : Q.Off Z) (g) : (Q.image (perm g)).Off (perm g Z) := fun a => (h a).perm g
theorem off_emb (h : Q.Off Z) (σ : SitedFieldEmbedding L L') : (Q.image σ.toEmb).Off (σ Z) := fun a => (h a).imp fun _ => .imp σ.on σ.on

theorem In.perm_mix (o : Q.In (On S)) (e : ∀ s ∈ S, g s = s) (X : α → L.Sub ι) : perm g (Q.mix X) = Q.mix fun a => perm g (X a) := by
  rw [Q.map_mix, o.fixed e]

end Sited

variable [Tensor L] [Tensor L'] (Q : Partition L α) {X Y : α → L.Sub ι} {Z : L.Sub ι} {C P : Class L}

theorem mix_const (z : Q.Off Z) : (Q.mix fun _ => Z) = Z := by rw [mix, ← inf_pow_finsetSup fun a _ => z a]; simp

theorem mix_sup (x : ∀ a, Q.Off (X a)) (y : ∀ a, Q.Off (Y a)) : (Q.mix fun a => X a ⊔ Y a) = Q.mix X ⊔ Q.mix Y :=
  (sup_congr rfl fun a _ => sup_inf_pow (x a a) (y a a)).trans sup_sup

theorem mix_map (f : Mat ι κ) (x : ∀ a, Q.Off (X a)) : (Q.mix fun a => (X a).map f) = (Q.mix X).map f := by
  simp only [mix, Lin.Sub.map_finsetSup, map_inf_pow (x _ _)]

theorem mix_finsetSup {s : Finset γ} {X : α → γ → L.Sub ι} (x : ∀ a, ∀ c ∈ s, Q.Off (X a c)) :
    (Q.mix fun a => s.sup (X a)) = s.sup fun c => Q.mix (X · c) :=
  (sup_congr rfl fun a _ => finsetSup_inf_pow fun c h => x a c h a).trans (Finset.sup_comm ..)

theorem mix_relImage {R : α → L.Sub (ι ⊕ κ)} (r : ∀ a, Q.Off (R a)) (x : ∀ a, Q.Off (X a)) :
    (Q.mix fun a => (R a).relImage (X a)) = (Q.mix R).relImage (Q.mix X) := by
  unfold relImage; rw [Q.mix_map _ fun a => Q.Off.inf (Q.Off.comap (x a)) (r a), mix_inf, mix_comap]

theorem mix_relPreimage {R : α → L.Sub (κ ⊕ ι)} (r : ∀ a, Q.Off (R a)) (x : ∀ a, Q.Off (X a)) :
    (Q.mix fun a => (R a).relPreimage (X a)) = (Q.mix R).relPreimage (Q.mix X) := by
  unfold relPreimage; rw [Q.mix_map _ fun a => Q.Off.inf (Q.Off.comap (x a)) (r a), mix_inf, mix_comap]

theorem mix_pack {Ψ : L.Sub (ι ⊕ κ)} (r : Q.Off Ψ) (x : ∀ a, Q.Off (X a)) : (Q.mix fun a => pack Ψ (X a)) = pack Ψ (Q.mix X) := by
  unfold pack; rw [Q.mix_map _ fun a => Q.Off.inf r (Q.Off.comap (x a)), mix_inf, mix_comap, Q.mix_const r]

theorem mix_inf_const (X : α → L.Sub ι) (z : Q.Off Z) : (Q.mix fun a => X a ⊓ Z) = Q.mix X ⊓ Z := by rw [mix_inf, Q.mix_const z]
theorem mix_sup_const (x : ∀ a, Q.Off (X a)) (z : Q.Off Z) : (Q.mix fun a => X a ⊔ Z) = Q.mix X ⊔ Z := by
  rw [Q.mix_sup x fun _ => z, Q.mix_const z]

theorem rk_mix (x : ∀ a, Q.Off (X a)) : rk (Q.mix X) = ∑ a, rk (Q a) * rk (X a) := by
  unfold mix
  induction (univ : Finset α) using Finset.cons_induction with
  | empty => simp
  | cons a s n e =>
    rw [sup_cons, sum_cons, ← e, mul_comm, ← rk_inf_pow (x a a), ← rk_sup_add_inf, left_eq_add, rk_eq_zero, ← le_bot_iff, ← pow_bot,
      ← (Q.disjoint_sup (disjoint_singleton_left.2 n)).eq_bot, pow_inf, sup_singleton, pow_finsetSup]
    exact inf_le_inf inf_le_right (sup_mono_fun fun _ _ => inf_le_right)

theorem rk_mix_inf_mix (x : ∀ a, Q.Off (X a)) (y : ∀ a, Q.Off (Y a)) : rk (Q.mix X ⊓ Q.mix Y) = ∑ a, rk (Q a) * rk (X a ⊓ Y a) := by
  rw [← mix_inf, Q.rk_mix fun a => Q.Off.inf (x a) (y a)]

theorem excess_mix₂ (x : ∀ a, Q.Off (X a)) (y : ∀ a, Q.Off (Y a)) : exc (Q.mix X) (Q.mix Y) = ∑ a, rk (Q a) * exc (X a) (Y a) := by
  simp only [excess_eq_rank_sub_rank_inf₂, Q.rk_mix x, Q.rk_mix_inf_mix x y, mul_sub, sum_sub_distrib]

theorem dist_mix (x : ∀ a, Q.Off (X a)) (y : ∀ a, Q.Off (Y a)) : dist (Q.mix X) (Q.mix Y) = ∑ a, rk (Q a) * dist (X a) (Y a) := by
  simp only [dist_eq_excess_add_excess, Q.excess_mix₂ x y, Q.excess_mix₂ y x, mul_add, sum_add_distrib]

theorem rk_mix_inf (x : ∀ a, Q.Off (X a)) (z : Q.Off Z) : rk (Q.mix X ⊓ Z) = ∑ a, rk (Q a) * rk (X a ⊓ Z) := by
  rw [← Q.rk_mix_inf_mix x fun _ => z, Q.mix_const z]
theorem excess_mix_left (x : ∀ a, Q.Off (X a)) (z : Q.Off Z) : exc (Q.mix X) Z = ∑ a, rk (Q a) * exc (X a) Z := by
  rw [← Q.excess_mix₂ x fun _ => z, Q.mix_const z]
theorem excess_mix_right (z : Q.Off Z) (x : ∀ a, Q.Off (X a)) : exc Z (Q.mix X) = ∑ a, rk (Q a) * exc Z (X a) := by
  rw [← Q.excess_mix₂ (fun _ => z) x, Q.mix_const z]
theorem dist_mix_left (x : ∀ a, Q.Off (X a)) (z : Q.Off Z) : dist (Q.mix X) Z = ∑ a, rk (Q a) * dist (X a) Z := by
  rw [← Q.dist_mix x fun _ => z, Q.mix_const z]

@[simp] theorem mean_const (c : ℝ) : ∑ a, rk (Q a) * c = c := by simp [← sum_mul]

theorem mean_le_mean {f g : α → ℝ} (h : ∀ a, Q a ≠ ⊥ → f a ≤ g a) : ∑ a, rk (Q a) * f a ≤ ∑ a, rk (Q a) * g a := sum_le_sum fun a _ => by
  by_cases e : Q a = ⊥
  · simp [e, rk_bot]
  · exact mul_le_mul_of_nonneg_left (h a e) (rk_nonneg _)

theorem mean_le {f : α → ℝ} {c : ℝ} (h : ∀ a, Q a ≠ ⊥ → f a ≤ c) : ∑ a, rk (Q a) * f a ≤ c := by simpa using Q.mean_le_mean h
theorem le_mean {f : α → ℝ} {c : ℝ} (h : ∀ a, Q a ≠ ⊥ → c ≤ f a) : c ≤ ∑ a, rk (Q a) * f a := by simpa using Q.mean_le_mean h

theorem rk_mix_eq {c : ℝ} (x : ∀ a, Q.Off (X a)) (h : ∀ a, rk (X a) = c) : rk (Q.mix X) = c := by simp [Q.rk_mix x, h]
theorem excess_mix_le {c : ℝ} (x : ∀ a, Q.Off (X a)) (y : ∀ a, Q.Off (Y a)) (h : ∀ a, exc (X a) (Y a) ≤ c) : exc (Q.mix X) (Q.mix Y) ≤ c :=
  Q.excess_mix₂ x y ▸ Q.mean_le fun a _ => h a
theorem dist_mix_le {c : ℝ} (x : ∀ a, Q.Off (X a)) (y : ∀ a, Q.Off (Y a)) (h : ∀ a, dist (X a) (Y a) ≤ c) : dist (Q.mix X) (Q.mix Y) ≤ c :=
  Q.dist_mix x y ▸ Q.mean_le fun a _ => h a

theorem mix_le_mix_iff (x : ∀ a, Q.Off (X a)) (y : ∀ a, Q.Off (Y a)) : Q.mix X ≤ Q.mix Y ↔ ∀ a, Q a ≠ ⊥ → X a ≤ Y a := by
  refine ⟨fun h a n => (inf_pow_le_iff (x a a) (y a a) n).1 ?_, Q.mix_le_mix⟩
  have := inf_le_inf_right ((Q a).pow ι) h
  rw [mix_inf_event, mix_inf_event] at this
  exact this.trans inf_le_left

theorem mix_inj (x : ∀ a, Q.Off (X a)) (y : ∀ a, Q.Off (Y a)) : Q.mix X = Q.mix Y ↔ ∀ a, Q a ≠ ⊥ → X a = Y a :=
  ⟨fun h a n => ((Q.mix_le_mix_iff x y).1 h.le a n).antisymm ((Q.mix_le_mix_iff y x).1 h.ge a n), Q.mix_congr⟩
theorem mix_le_iff (x : ∀ a, Q.Off (X a)) (z : Q.Off Z) : Q.mix X ≤ Z ↔ ∀ a, Q a ≠ ⊥ → X a ≤ Z := by
  rw [← Q.mix_le_mix_iff x fun _ => z, Q.mix_const z]
theorem le_mix_iff (z : Q.Off Z) (x : ∀ a, Q.Off (X a)) : Z ≤ Q.mix X ↔ ∀ a, Q a ≠ ⊥ → Z ≤ X a := by
  rw [← Q.mix_le_mix_iff (fun _ => z) x, Q.mix_const z]

variable {Q}

theorem In.copious_iff (h : Q.In P) (c : P.IsCopyClosedClass) (x : ∀ a, Q.Off (X a)) : P (Q.mix X) ↔ ∀ a, Q a ≠ ⊥ → P (X a) :=
  ⟨fun m a n => c.of_inf_pow (x a a) n (Q.mix_inf_event X a ▸ P.inf m (P.pow (h a))), h.mix'⟩

theorem In.mem_iff {F : SubField L} (h : Q.In F.toClass) (x : ∀ a, Q.Off (X a)) : F (Q.mix X) ↔ ∀ a, Q a ≠ ⊥ → F (X a) :=
  h.copious_iff ⟨F.closed, F.perm_mem⟩ x

theorem _root_.GaussianFoundations.PPoint.map_mix' (ξ : PPoint C P L') {Q' : Partition L' α} (h : Q.In P) (e : ∀ a, ξ (Q a) = Q' a) (m : ∀ a, P (X a))
    (x : ∀ a, Q.Off (X a)) : ξ (Q.mix X) = Q'.mix fun a => ξ (X a) := by
  have o a : Q'.Off (ξ (X a)) := fun b => e b ▸ ξ.indep (m a) (h b) (x a b)
  have p a := P.inf (m a) (P.pow (h a))
  refine (eq_of_le_of_rk_le (Q'.mix_le_iff'.2 fun a => le_trans (ge_of_eq ?_) (ξ.mono (p a) (h.mix m) (Q.inf_le_mix X a))) ?_).symm
  · refine eq_of_le_of_rk_le (by rw [← e, ← ξ.map_pow (h a)]; exact ξ.inf_le (m a) (P.pow (h a))) ?_
    rw [rk_inf_pow (o a a), ← e, ξ.rk_eq (p a), rk_inf_pow (x a a), ξ.rk_eq (m a), ξ.rk_eq (h a)]
  · simp [ξ.rk_eq (h.mix m), Q.rk_mix x, Q'.rk_mix o, ← e, ξ.rk_eq (m _), ξ.rk_eq (h _)]

theorem _root_.GaussianFoundations.PPoint.map_mix (ξ : PPoint C P L') (h : Q.In C) (m : ∀ a, P (X a)) (x : ∀ a, Q.Off (X a)) :
    ξ (Q.mix X) = (Q.value ξ h).mix fun a => ξ (X a) := ξ.map_mix' (h.mono ξ.le) (fun _ => rfl) m x

theorem _root_.GaussianFoundations.Galois.Point.map_mix (ξ : Point L L') {Q' : Partition L' α} (e : ∀ a, ξ (Q a) = Q' a) (x : ∀ a, Q.Off (X a)) :
    ξ (Q.mix X) = Q'.mix fun a => ξ (X a) := by
  have o a : Q'.Off (ξ (X a)) := fun b => e b ▸ (x a b).imp fun _ => .imp ξ.on ξ.on
  refine (eq_of_le_of_rk_le (Q'.mix_le_iff'.2 fun a => le_trans (ge_of_eq ?_) (ξ.mono (Q.inf_le_mix X a))) ?_).symm
  · refine eq_of_le_of_rk_le (by rw [← e, ← ξ.map_pow]; exact ξ.inf_le ..) ?_
    rw [rk_inf_pow (o a a)]; simp [← e, ξ.rk_eq, rk_inf_pow (x a a)]
  · simp [ξ.rk_eq, Q.rk_mix x, Q'.rk_mix o, ← e]

theorem _root_.GaussianFoundations.PHom.map_mix (φ : PHom P L') {Q' : Partition L' α} (h : Q.In P) (e : ∀ a, φ (Q a) = Q' a) (m : ∀ a, P (X a)) :
    φ (Q.mix X) = Q'.mix fun a => φ (X a) := by
  rw [mix, φ.map_finsetSup fun a _ => P.inf (m a) (P.pow (h a))]
  exact sup_congr rfl fun a _ => by rw [φ.map_inf (m a) (P.pow (h a)), φ.map_pow (h a), e]

variable (Q)

open Classical in
def map (f : α → β) : Partition L β where
  event b := ({a | f a = b} : Finset α).sup Q
  sup_eq := top_unique (Q.sup_eq ▸ Finset.sup_le fun a _ => le_sup_of_le (mem_univ (f a)) (le_sup (by simp)))
  sum_rk := by simp only [Q.rk_sup]; exact (sum_fiberwise univ f _).trans Q.sum_rk

theorem map_apply [DecidableEq β] (f : α → β) (b) : Q.map f b = ({a | f a = b} : Finset α).sup Q := by simp only [map]; congr!
theorem rk_map [DecidableEq β] (f : α → β) (b) : rk (Q.map f b) = ∑ a with f a = b, rk (Q a) := by rw [map_apply, rk_sup]

theorem mix_comp (f : α → β) {X : β → L.Sub ι} (x : ∀ b, Q.Off (X b)) : (Q.mix fun a => X (f a)) = (Q.map f).mix X := by
  classical
  refine eq_of_forall_ge_iff fun Z => ?_
  simp only [mix_le_iff', map_apply, inf_pow_finsetSup fun a _ => x _ a, Finset.sup_le_iff]
  grind

def prod (R : Partition L β) (i : R.In Q.Off) : Partition L (α × β) where
  event p := Q p.1 ⊓ R p.2
  sup_eq := by
    rw [← univ_product_univ, sup_product_right, ← R.sup_eq]
    exact sup_congr rfl fun b _ => by simpa [mix, inf_comm] using Q.mix_const (i b)
  sum_rk := by simp [(i _ _).symm.rk_inf, Fintype.sum_prod_type, ← mul_sum]

variable {R : Partition L β} {i : R.In Q.Off}

@[simp] theorem prod_apply (p) : Q.prod R i p = Q p.1 ⊓ R p.2 := rfl
theorem rk_prod (p) : rk (Q.prod R i p) = rk (Q p.1) * rk (R p.2) := (i _ _).symm.rk_inf

theorem prod_mix (X : α × β → L.Sub ι) : (Q.prod R i).mix X = Q.mix fun a => R.mix fun b => X (a, b) := by
  rw [mix, ← univ_product_univ, sup_product_left]
  refine sup_congr rfl fun a _ => ?_
  rw [← R.mix_inf_const _ (R.Off.pow fun b => (i b a).symm)]
  simp [mix, pow_inf, inf_assoc]

variable {Q}

theorem In.symm (i : R.In Q.Off) : Q.In R.Off := fun a b => (i b a).symm

theorem mix_comm (i : R.In Q.Off) (X : α → β → L.Sub ι) : (Q.mix fun a => R.mix (X a)) = R.mix fun b => Q.mix (X · b) := by
  rw [← Q.prod_mix (i := i) fun p => X p.1 p.2, ← R.prod_mix (i := i.symm) fun p => X p.2 p.1]
  exact eq_of_forall_ge_iff fun Z => by simpa [mix_le_iff', inf_comm (R _)] using forall_comm

protected theorem In.map (h : Q.In P) (f : α → β) : (Q.map f).In P := fun _ => P.finsetSup fun a _ => h a
protected theorem In.prod (h : Q.In P) (h' : R.In P) : (Q.prod R i).In P := fun _ => P.inf (h _) (h' _)
theorem off_map (z : Q.Off Z) (f : α → β) : (Q.map f).Off Z := fun _ => (Indep.finsetSup fun a _ => (z a).symm).symm
theorem off_prod (z : Q.Off Z) (z' : R.Off Z) : (Q.prod R i).Off Z := fun _ => (z _).inf_right (z' _)

end Partition

def _root_.GaussianFoundations.Galois.Label.partition [Ranked L] {U : Type*} [MeasurableSpace U] (u : Label L U) (f : U → α)
    (m : ∀ a, MeasurableSet (f ⁻¹' {a})) : Partition L α where
  event a := u (f ⁻¹' {a})
  sup_eq := by
    have (s : Finset α) : MeasurableSet (f ⁻¹' s) ∧ (s.sup fun a => u (f ⁻¹' {a})) = u (f ⁻¹' s) := by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s _ e => rw [coe_cons, Set.insert_eq, Set.preimage_union, sup_cons, e.2, u.union (m a) e.1]; exact ⟨(m a).union e.1, rfl⟩
    simp [(this _).2]
  sum_rk := by simp [u.rk_eq (m _), MeasureTheory.sum_measureReal_preimage_singleton (μ := u.law) univ fun a _ => m a]

@[simp] theorem _root_.GaussianFoundations.Galois.Label.partition_apply [Ranked L] {U : Type*} [MeasurableSpace U] (u : Label L U) (f : U → α) (m a) :
    u.partition f m a = u (f ⁻¹' {a}) := rfl

variable [Tensor L] [Complete L] {k : SubField L}

theorem _root_.GaussianFoundations.Galois.SubField.HasPackings.exists_partition_on (h : k.HasPackings) {p : α → ℝ} (p0 : ∀ a, 0 ≤ p a) (p1 : ∑ a, p a = 1)
    (c : S.Countable) :
    ∃ (Q : Partition L α) (T : Set Site), (∀ a, rk (Q a) = p a) ∧ Q.In k.toClass ∧ T.Countable ∧ Disjoint S T ∧ Q.In (On T) := by
  let _ : MeasurableSpace α := ⊤
  let q := PMF.ofFintype (fun a => .ofReal (p a)) (by rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => p0 a, p1, ENNReal.ofReal_one])
  obtain ⟨u, T, e, m, c, d, o⟩ := h.exists_label q.toMeasure c
  refine ⟨u.partition id fun _ => .of_discrete, T, fun a => ?_, fun _ => m _, c, d, fun _ => o _⟩
  rw [u.partition_apply, Set.preimage_id, u.rk_eq .of_discrete, e, MeasureTheory.Measure.real, q.toMeasure_apply_singleton a .of_discrete]
  simp [q, p0]

theorem _root_.GaussianFoundations.Galois.SubField.HasPackings.exists_partition (h : k.HasPackings) {p : α → ℝ} (p0 : ∀ a, 0 ≤ p a) (p1 : ∑ a, p a = 1)
    (c : S.Countable) : ∃ Q : Partition L α, (∀ a, rk (Q a) = p a) ∧ Q.In k.toClass ∧ Q.In (On Sᶜ) :=
  let ⟨Q, _, e, m, _, d, o⟩ := h.exists_partition_on p0 p1 c
  ⟨Q, e, m, fun a => On.compl (o a) d⟩

theorem _root_.GaussianFoundations.Galois.SubField.HasPackings.exists_uniform (h : k.HasPackings) (α : Type*) [Fintype α] [Nonempty α] (c : S.Countable) :
    ∃ Q : Partition L α, (∀ a, rk (Q a) = (Fintype.card α : ℝ)⁻¹) ∧ Q.In k.toClass ∧ Q.In (On Sᶜ) :=
  h.exists_partition (fun _ => by positivity) (by simp) c

end Maass

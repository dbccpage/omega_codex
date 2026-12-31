import Gln.GaussianModel.SteinbergRankThree.Lamination.ExactSequences.RegularModules.Basic
import Mathlib.Data.Fin.VecNotation

namespace SteinbergRankThree.Lam.Scalars

open Filter

variable {R V V' : Type*} [Ring R] [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V']

structure Intertwines (Q : Scalars R V) (Q' : Scalars R V') (M : ℝ → Submodule R V) (φ : ℝ → V →ₗ[R] V') : Prop where
  m_eq : Q.m = Q'.m
  comm : ∀ v ≥ 0, ∀ w > 0, ∀ c, ∀ x ∈ M v, φ (v + w) (Q.q w c x) = Q'.q w (c.cast m_eq) (φ v x)

variable {Q : Scalars R V} {Q' : Scalars R V'} {M N : ℝ → Submodule R V} {M' : ℝ → Submodule R V'} {φ : ℝ → V →ₗ[R] V'} {v w : ℝ}

theorem Intertwines.mono (i : Q.Intertwines Q' M φ) (l : ∀ v ≥ 0, N v ≤ M v) : Q.Intertwines Q' N φ :=
  ⟨i.m_eq, fun v p w o c x m => i.comm v p w o c x (l v p m)⟩

theorem Graded.comap (h : Q.Graded M) (i : Q.Intertwines Q' M φ) (k : Q'.Graded M') : Q.Graded fun v => M v ⊓ (M' v).comap (φ v) :=
  fun v p w o c x m => ⟨h v p w o c x m.1, Submodule.mem_comap.2 (i.comm v p w o c x m.1 ▸ k v p w o _ _ m.2)⟩

theorem Graded.ker (h : Q.Graded M) (i : Q.Intertwines Q' M φ) : Q.Graded fun v => M v ⊓ LinearMap.ker (φ v) := h.comap i .bot

theorem Graded.map (h : Q.Graded M) (i : Q.Intertwines Q' M φ) : Q'.Graded fun v => (M v).map (φ v) := by
  rintro v p w o c _ ⟨x, m, rfl⟩
  exact ⟨_, h v p w o (c.cast i.m_eq.symm) x m, i.comm v p w o _ x m⟩

theorem Intertwines.map_kos {q : ℝ → Fin Q.m → Module.End R V'} {u} (i : Q.Intertwines ⟨Q.m, q, @u⟩ M φ) (p : 0 ≤ v) (o : 0 < w)
    {f : Finset (Fin Q.m) → V} (m : ∀ S, f S ∈ M (v + S.card * w)) (S) :
    φ (v + S.card * w) (kos (Q.q w) f S) = kos (q w) (fun S => φ (v + S.card * w) (f S)) S :=
  Lam.map_kos _ fun c k => degree_erase k v w ▸ i.comm _ (by positivity) w o c _ (m _)

theorem Regular.map (h : Q.Regular M) (i : Q.Intertwines Q' M φ) (k : Q.Regular fun v => M v ⊓ LinearMap.ker (φ v)) :
    Q'.Regular fun v => (M v).map (φ v) := by
  obtain ⟨n, q, u⟩ := Q'
  obtain rfl : Q.m = n := i.m_eq
  refine ⟨h.graded.map i, fun v p w o f' m z => ?_⟩
  choose f m e using m
  obtain rfl := funext e
  obtain ⟨a, am, ae⟩ := k.exact v p w o (kos (Q.q w) f) (fun S => ⟨h.graded.kos_mem p o m S, (i.map_kos p o m S).trans (congr_fun z S)⟩)
    (kos_kos (Q.commute o) _)
  obtain ⟨g, gm, ge⟩ := h.exact v p w o (f - a) (fun S => sub_mem (m S) (am S).1) (by rw [kos_sub, ae, sub_self])
  refine ⟨fun S => φ (v + S.card * w) (g S), fun S => ⟨_, gm S, rfl⟩, funext fun S => (i.map_kos p o gm S).symm.trans ?_⟩
  rw [ge, Pi.sub_apply, map_sub, (am S).2, sub_zero]

theorem Regular.ker (h : Q.Regular M) (i : Q.Intertwines Q' M φ) (r : Q'.Regular fun v => (M v).map (φ v)) :
    Q.Regular fun v => M v ⊓ LinearMap.ker (φ v) := by
  obtain ⟨n, q, u⟩ := Q'
  obtain rfl : Q.m = n := i.m_eq
  refine ⟨h.graded.ker i, fun v p w o f m z => ?_⟩
  obtain ⟨g, gm, rfl⟩ := h.exact v p w o f (fun S => (m S).1) z
  obtain ⟨a', am, ae⟩ := r.exact v p w o (fun S => φ (v + S.card * w) (g S)) (fun S => ⟨_, gm S, rfl⟩)
    (funext fun S => (i.map_kos p o gm S).symm.trans (m S).2)
  choose a am e using am
  obtain rfl := funext e
  refine ⟨g - kos (Q.q w) a, fun S => ⟨sub_mem (gm S) (h.graded.kos_mem p o am S), ?_⟩, by rw [kos_sub, kos_kos (Q.commute o), sub_zero]⟩
  exact LinearMap.sub_mem_ker_iff.2 ((i.map_kos p o am S).trans (congr_fun ae S)).symm

theorem Graded.regular (h : Q.Graded M) (i : Q.Intertwines Q' M φ) (k : Q.Regular fun v => M v ⊓ LinearMap.ker (φ v))
    (r : Q'.Regular fun v => (M v).map (φ v)) : Q.Regular M := by
  obtain ⟨n, q, u⟩ := Q'
  obtain rfl : Q.m = n := i.m_eq
  refine ⟨h, fun v p w o f m z => ?_⟩
  obtain ⟨a', am, ae⟩ := r.exact v p w o (fun S => φ (v + S.card * w) (f S)) (fun S => ⟨_, m S, rfl⟩)
    (funext fun S => (i.map_kos p o m S).symm.trans (by simp [z]))
  choose a am e using am
  obtain rfl := funext e
  obtain ⟨g, gm, ge⟩ := k.exact v p w o (f - kos (Q.q w) a) (fun S => ⟨sub_mem (m S) (h.kos_mem p o am S),
    LinearMap.sub_mem_ker_iff.2 ((i.map_kos p o am S).trans (congr_fun ae S)).symm⟩) (by rw [kos_sub, kos_kos (Q.commute o), z, sub_zero])
  exact ⟨g + a, fun S => add_mem (gm S).1 (am S), by rw [kos_add, ge, sub_add_cancel]⟩

theorem Intertwines.le_ker (i : Q.Intertwines Q' M φ) (h : Q.Graded M) (a : Q'.Regular M') (l : (M v).map (φ v) ≤ M' v) (p : 0 ≤ v) (o : v ≤ w)
    (e : M w ≤ LinearMap.ker (φ w)) : M v ≤ LinearMap.ker (φ v) :=
  Submodule.map_le_iff_le_comap.1 (Regular.bot.le_of_le a (h.map i) bot_le l p o (Submodule.map_le_iff_le_comap.2 e))

theorem Graded.regular_map_iff (h : Q.Graded M) (i : Q.Intertwines Q' M φ) (k : ∀ v ≥ 0, ∀ x ∈ M v, φ v x = 0 → x = 0) :
    Q'.Regular (fun v => (M v).map (φ v)) ↔ Q.Regular M :=
  have k : Q.Regular fun v => M v ⊓ LinearMap.ker (φ v) := Regular.bot.congr fun v p => (eq_bot_iff.2 fun x m => k v p x m.1 m.2).symm
  ⟨h.regular i k, fun h => h.map i k⟩

theorem Regular.sup_iff (h : Q.Regular M) (k : Q.Regular N) : Q.Regular (fun v => M v ⊔ N v) ↔ Q.Regular fun v => M v ⊓ N v := by
  let B (v) : Submodule R (Fin 2 → V) := .pi .univ fun k => ![M, N] k v
  have b : (Q.pi _).Regular B := .pi (Fin.forall_fin_two.2 ⟨h, k⟩)
  have m {v x} : x ∈ B v ↔ x 0 ∈ M v ∧ x 1 ∈ N v := by simp [B]
  let s : (Fin 2 → V) →ₗ[R] V := .proj 0 + .proj 1
  let d : V →ₗ[R] Fin 2 → V := .pi ![1, -1]
  have i : (Q.pi _).Intertwines Q B fun _ => s := ⟨rfl, fun _ _ w _ c x _ => (map_add (Q.q w c) (x 0) (x 1)).symm⟩
  have j : Q.Intertwines (Q.pi _) (fun v => M v ⊓ N v) fun _ => d :=
    ⟨rfl, fun _ _ w _ c x _ => funext (Fin.forall_fin_two.2 ⟨rfl, (map_neg (Q.q w c) x).symm⟩)⟩
  have e (v) : M v ⊔ N v = (B v).map s := Submodule.ext fun x => Submodule.mem_sup.trans
    ⟨fun ⟨y, a, z, b, e⟩ => ⟨![y, z], m.2 ⟨a, b⟩, e⟩, fun ⟨y, a, e⟩ => ⟨_, (m.1 a).1, _, (m.1 a).2, e⟩⟩
  have f (v) : (M v ⊓ N v).map d = B v ⊓ LinearMap.ker s := by
    refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun x a => ⟨m.2 ⟨a.1, neg_mem a.2⟩, add_neg_cancel x⟩) fun x ⟨a, z⟩ => ?_
    have z : -x 0 = x 1 := neg_eq_of_add_eq_zero_right z
    exact ⟨x 0, ⟨(m.1 a).1, (N v).neg_mem_iff.1 (z ▸ (m.1 a).2)⟩, funext (Fin.forall_fin_two.2 ⟨rfl, z⟩)⟩
  rw [← (h.graded.inf k.graded).regular_map_iff j fun _ _ _ _ z => congr_fun z 0]
  simp only [e, f]
  exact ⟨b.ker i, b.map i⟩

theorem Regular.sup (h : Q.Regular M) (k : Q.Regular N) (i : Q.Regular fun v => M v ⊓ N v) : Q.Regular fun v => M v ⊔ N v := (h.sup_iff k).2 i

theorem Regular.inf (h : Q.Regular M) (k : Q.Regular N) (s : Q.Regular fun v => M v ⊔ N v) : Q.Regular fun v => M v ⊓ N v := (h.sup_iff k).1 s

variable {ε : Type*} [DecidableEq ε]

variable (Q) in
structure Suitable (M : Finset ε → ℝ → Submodule R V) : Prop where
  regular (A : Finset ε) : Q.Regular (M A)
  anti (A : Finset ε) (e : ε) : ∀ v ≥ 0, M (insert e A) v ≤ M A v
  large {A B : Finset ε} {e : ε} : Disjoint A B → e ∉ A → e ∉ B →
    ∃ᶠ v in atTop, M (insert e A) v ⊓ ⨆ b ∈ B, M (insert b A) v ≤ ⨆ b ∈ B, M (insert b (insert e A)) v

namespace Suitable

variable {M : Finset ε → ℝ → Submodule R V} (h : Q.Suitable M) (A B : Finset ε)

include h

theorem inf_iSup_of_regular (e) (r : Q.Regular fun v => ⨆ b ∈ B, M (insert b (insert e A)) v) (p : 0 ≤ v) :
    M (insert e A) v ⊓ ⨆ b ∈ B, M (insert b A) v = ⨆ b ∈ B, M (insert b (insert e A)) v := by
  have l : ⨆ b ∈ B, M (insert b (insert e A)) v ≤ M (insert e A) v := iSup₂_le fun b _ => h.anti _ b v p
  refine le_antisymm ?_ (le_inf l (iSup₂_mono fun b _ => Finset.insert_comm e b A ▸ h.anti _ e v p))
  by_cases a : e ∈ A
  · simp only [Finset.insert_eq_of_mem a, inf_le_right]
  by_cases! d : ∃ b ∈ B, b ∈ insert e A
  · obtain ⟨b, m, k⟩ := d
    exact inf_le_left.trans (le_iSup₂_of_le b m (by rw [Finset.insert_eq_of_mem k]))
  exact r.saturated (h.regular _) ((h.regular _).graded.inf (.iSup fun _ => .iSup fun _ => (h.regular _).graded)) l inf_le_left p
    (h.large (Finset.disjoint_right.2 (by grind)) a (by grind))

theorem regular_iSup : Q.Regular fun v => ⨆ b ∈ B, M (insert b A) v := by
  induction B using Finset.induction_on generalizing A with
  | empty => simpa using Regular.bot
  | insert e B _ ih =>
    simp only [Finset.iSup_insert]
    exact (h.regular _).sup (ih A) ((ih (insert e A)).congr fun v p => (h.inf_iSup_of_regular A B e (ih _) p).symm)

theorem inf_iSup (e) (p : 0 ≤ v) : M (insert e A) v ⊓ ⨆ b ∈ B, M (insert b A) v = ⨆ b ∈ B, M (insert b (insert e A)) v :=
  h.inf_iSup_of_regular A B e (h.regular_iSup _ B) p

end SteinbergRankThree.Lam.Scalars.Suitable

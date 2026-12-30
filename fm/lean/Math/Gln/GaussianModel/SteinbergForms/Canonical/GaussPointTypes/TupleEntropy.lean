import Gln.GaussianModel.SteinbergForms.Canonical.GaussPointTypes.Domination
import Gln.GaussianModel.MaassForms.Variety.Hull.Basic

noncomputable section
namespace SteinbergForms.Canonical.Types
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology Finset Lin.Sub

variable {K : Lin} [Tensor K] {α β ι κ : Type} [Finite ι] [Finite κ] {S T : Set Site} {g : ℕ → Equiv.Perm Site} {m : ℕ} {θ : ℝ} {A B : K.Sub Unit}

theorem power_succ : power g (m + 1) A = power g m A ⊓ perm (g m) A := by simp [power, range_add_one, inf_comm]

theorem on_power (c : Copies ∅ T g) (o : On T A) : On (g m '' T)ᶜ (power g m A) :=
  inf_induction (Class.top _) (fun _ a _ => Class.inf _ a) fun _ i => On.compl (On.image o _) (c.pairwise (mem_range.1 i).ne')

theorem sys_power (c : Copies ∅ T g) (o : On T A) : sys A ⊥ ^ m = sys (power g m A) ⊥ := by
  induction m with
  | zero => rfl
  | succ m h =>
    rw [pow_succ, h, ← sys_perm (g m) A ⊥, sys_mul_of_disjoint disjoint_compl_left (on_power c o) (Class.bot _) (On.image o (g m)) (On.image (Class.bot _) _)]
    simp [power_succ]

def Flat (k : SubField K) (A : K.Sub Unit) : Prop := ∀ ρ > rk A, ∃ C, ∀ (m : ℕ), ∀ t > 0, (sys A ⊥ ^ m).raw k (t ^ 2)⁻¹ ≤ C * ρ ^ m / t

variable [ValuedField K]

theorem volume_eq_test [Fintype β] (F : Finset β) (B : β → K.Sub Unit) :
    volume g m θ F B = test θ (∑ b ∈ F, .pull (b, ·)) (.pi fun b => power g m (B b)) := by
  classical
  rw [volume, test, lat_pi]; congr 2
  refine le_antisymm (Finset.sup_le fun b i x k => mem_map.2 ⟨fun p => if p.1 = b then x p.2 else 0, Lin.Sub.mem_pi.2 fun a => ?_, by ext; simp [i]⟩)
    (map_le_iff.2 fun x k => ?_)
  · by_cases e : a = b <;> simp [e, ← Pi.zero_def, k]
  · simpa using sum_mem fun b i => le_sup (f := fun b => lat (power g m (B b))) (s := F) i (Lin.Sub.mem_pi.1 k b)

theorem Flat.volume_le {E F : Lin} [Tensor E] [Complete E] [Tensor F] [Complete F] {c : SitedFieldEmbedding E F} {A} (h : Flat c.range A) : ∃ C : ℝ → ℝ,
    ∀ {K : Lin} [Tensor K] [ValuedField K] {β : Type} {T g} {j : SitedFieldEmbedding E K} {ψ : β → SitedFieldEmbedding F K}, Copies ∅ T g → On T A → (∀ b, (ψ b).comp c = j) →
      ∀ m, ∀ θ > 0, ∀ ρ > rk A, ∀ s, volume g m θ s (ψ · A) ≤ C ρ * ρ ^ m * √(#s) := by
  choose! C h using h
  refine ⟨(C · + 1), fun {K _ _ β T g j ψ} cop o e m θ p ρ l s => ?_⟩
  obtain rfl | n := s.eq_empty_or_nonempty
  · simp [volume]
  have ne := n
  have n : (0 : ℝ) < #s := mod_cast n.card_pos
  have := (rk_nonneg A).trans_lt l
  have k := (h ρ l m √(#s) (by positivity)).trans_lt (show _ < (C ρ + 1) * ρ ^ m / √(#s) by gcongr; simp)
  rw [sys_power cop o, Sys.raw_sys_eq_unnormalisedHull, Real.sq_sqrt n.le] at k
  have : Nonempty {X : F.Sub Unit // c.range X} := ⟨⊤, c.range.top⟩
  obtain ⟨⟨_, i⟩, k⟩ := exists_lt_of_ciInf_lt k
  obtain ⟨R, rfl⟩ := c.range_apply.1 i
  have one (b) : exc (power g m (ψ b A)) (j R) = exc (power g m A) (c R) := by
    rw [← e b, show power g m (ψ b A) = ψ b (power g m A) by simp [power]]; simp
  have sum := exc_finsetSup_le_sum (s := s) (a := fun b => power g m (ψ b A)) (b := fun _ => j R)
  rw [sup_const ne] at sum
  have tri := excess_triangle₄ (s.sup fun b => power g m (ψ b A)) (j R) ⊥
  refine ((div_le_iff₀' p).2 (len_ball_le (Finset.sup_le (by simp)) p.le)).trans ?_
  replace k := mul_lt_mul_of_pos_left k n
  rw [mul_add, mul_inv_cancel_left₀ n.ne', mul_div_left_comm, Real.div_sqrt] at k
  simp [one] at sum tri k ⊢
  linarith

theorem excMod_pi [Fintype α] (X Y : α → K.Sub ι) : excMod θ (.pi X) (.pi Y) = ∑ a, excMod θ (X a) (Y a) := by
  simp only [excMod, ← sum_div]
  rw [← len_pi _ _ fun _ => by within, pi_sup]; simp

theorem distMod_pi [Fintype α] (X Y : α → K.Sub ι) : distMod θ (.pi X) (.pi Y) = ∑ a, distMod θ (X a) (Y a) := by
  simp only [distMod, excMod_pi, sum_add_distrib]

theorem excMod_inf_indep {Q : K.Sub Unit} (a : On S A) (b : On S B) (q : On Sᶜ Q) (p : 0 < θ) : excMod θ (A ⊓ Q) (B ⊓ Q) ≤ excMod θ A B := by
  have e := mul_sup_eq (I := lat Q) (J := sub B) (J' := ball θ)
  rw [lat_mul, lat_mul, lat_mul] at e
  refine div_le_div_of_nonneg_right (le_trans ?_ (len_inf_right _ _ (sub Q))) p.le
  rw [lat_inf_sub, len_inf_of_le (by simp), ← len_inf_of_le (Z := sub B ⊔ _) (W := sub Q) (by simp)]
  exact len_mono_right _ (by rw [inf_comm, e, Hom.map_inf, inf_comm]; gcongr; simp) (by rw [← lat_inf_sub]; within)

theorem distMod_power (c : Copies ∅ T g) (a : On T A) (b : On T B) (p : 0 < θ) : distMod θ (power g m A) (power g m B) ≤ m * distMod θ A B := by
  have step {S} {A B Q : K.Sub Unit} (a : On S A) (b : On S B) (q : On Sᶜ Q) : distMod θ (A ⊓ Q) (B ⊓ Q) ≤ distMod θ A B :=
    add_le_add (excMod_inf_indep a b q p) (excMod_inf_indep b a q p)
  induction m with
  | zero => simp [power]
  | succ m h =>
    grw [power_succ, power_succ, distMod_triangle _ (power g m B ⊓ perm (g m) A) _, step (on_power c a) (on_power c b) (by simpa using On.image a (g m)), h,
      inf_comm, inf_comm (power ..), step (On.image a _) (On.image b _) (on_power c b)]
    simp [add_mul]

structure Isometric (Ψ : K.Sub (ι ⊕ Unit)) : Prop extends IsPacking Ψ where
  fst : rk (Ψ.map .fst) ≤ test 1 .fst Ψ
  snd : rk (Ψ.map .snd) ≤ test 1 .snd Ψ

theorem comap_ball_eq {X : K.Sub ι} {f : Mat ι κ} (i : X ⊓ ker f = ⊥) (h : rk (X.map f) ≤ test 1 f X) (t) : sub X ⊓ (ball t).comap f = sub X ⊓ ball t := by
  have e := congrArg (twist t ·) (lat_map (red_map_of_test h))
  simp only [Hom.map_map, twist_lat, ← map_inf_comap] at e
  replace i : sub X ⊓ ker f = ⊥ := by simpa using congrArg (sub ·) i
  replace e := congrArg (fun Y => Y.comap f ⊓ sub X) e
  simpa only [Lin.Sub.comap_map, sup_inf_assoc_of_le _ inf_le_left, inf_comm (Lin.Sub.ker f), i, sup_bot_eq] using e

namespace Isometric
variable {Ψ : K.Sub (ι ⊕ Unit)} (h : Isometric Ψ) {X Y : K.Sub ι}
include h

theorem pack_inf (N : K.Mod ι) (t) : pack (sub Ψ) (N ⊓ ball t) = pack (sub Ψ) N ⊓ ball t := by
  rw [pack, pack, ← map_inf_comap, Lin.Sub.comap_inf, ← inf_assoc, inf_right_comm, inf_right_comm _ (N.comap _), comap_ball_eq h.functional h.fst, comap_ball_eq h.injective h.snd]

theorem mark_eq (X : K.Sub ι) (N) : mark θ (pack Ψ X) (pack (sub Ψ) N) = len (pack (sub Ψ) (lat X)) (pack (sub Ψ) N ⊔ pack (sub Ψ) (ball θ)) / θ := by
  have top : pack (sub Ψ) ⊤ = ⊤ := by simpa [pack] using congrArg (sub ·) h.target
  rw [mark, lat, lat, h.pack_inf, ← top_inf_eq (ball (ι := ι) θ), h.pack_inf, top]; simp [pack]

theorem mark_pack {N} (o : On S Ψ) (x : On Sᶜ X) (n : Lies Sᶜ N) : mark θ (pack Ψ X) (pack (sub Ψ) N) = rk (packBase Ψ) * mark θ X N := by
  have inj {κ : Type} [Finite κ] {f : Mat (ι ⊕ Unit) κ} (i : Ψ ⊓ ker f = ⊥) {Y Z} (w : Y ≲ Z) : len ((sub Ψ ⊓ Y).map f) ((sub Ψ ⊓ Z).map f) = len (sub Ψ ⊓ Y) (sub Ψ ⊓ Z) :=
    len_map_eq (fun x m z => by
      have : sub Ψ ⊓ ker f = ⊥ := by simpa using congrArg (sub ·) i
      exact Lin.Sub.mem_bot.1 (this ▸ Lin.Sub.mem_inf.2 ⟨(show sub Ψ ⊓ Y ⊔ sub Ψ ⊓ Z ≤ sub Ψ by simp) m, by simpa using z⟩)) (Within.rfl.inf_inf w)
  have base : (sub Ψ).map .fst = (sub (packBase Ψ)).pow ι := by simpa using congrArg (sub ·) h.packs.map_fst
  have q : On S (packBase Ψ) := Class.comap _ (Class.map _ o)
  have drop (Y) (y : Lies Sᶜ Y) : (sub Ψ ⊓ Y.comap .fst).map .fst = lat (packBase Ψ) • Y := by rw [map_inf_comap, base, lat_smul, inf_comm]
  have sup : pack (sub Ψ) N ⊔ pack (sub Ψ) (ball θ) = pack (sub Ψ) (N ⊔ ball θ) := by
    have p := (h.hom sub).packs
    rw [← p.pack_unpack (_ ⊔ _), p.unpack_sup, p.unpack_pack, p.unpack_pack, ← p.pack_inf_base (N ⊔ _), ← Hom.map_packBase, ← lat_smul, ← lat_smul, ← lat_smul, smul_sup_eq]
  have w : (lat X).comap (.fst : Mat (ι ⊕ Unit) _) ≲ (N ⊔ ball θ).comap .fst := Within.comap (by within) _
  rw [h.mark_eq, sup, pack, pack, inj h.injective w, ← inj h.functional w, drop _ (by sites), drop _ (by sites), len_smul_right _ _ _, mark, mul_div_assoc]; simp

theorem perm (g) : Isometric (perm g Ψ) := ⟨h.1.perm g, by rw [← Hom.map_map, Emb.rk_eq, test_perm]; exact h.fst, by rw [← Hom.map_map, Emb.rk_eq, test_perm]; exact h.snd⟩

theorem distMod_le (o : On S Ψ) (x : On Sᶜ X) (y : On Sᶜ Y) (p : 0 < θ) : distMod θ (pack Ψ X) (pack Ψ Y) ≤ distMod θ X Y := by
  have k {X Y : K.Sub ι} (x : On Sᶜ X) (y : On Sᶜ Y) : excMod θ (pack Ψ X) (pack Ψ Y) ≤ excMod θ X Y := by
    rw [excMod, Hom.map_pack]
    exact (h.mark_pack o x (lies_sub.2 y)).trans_le (mul_le_of_le_one_left (mark_nonneg _ _ p.le) (by simpa using rk_le_card (packBase Ψ)))
  exact add_le_add (k x y) (k y x)

theorem exists_mark (t : T.Countable) (o : On Tᶜ Ψ) (N) : ∃ N', ∀ θ X, On T X → mark θ (pack Ψ X) N' = mark θ X N / Nat.card ι := by
  obtain ⟨S, d, s, o⟩ := On.exists_countable o
  obtain ⟨R, r, n⟩ := exists_lies N
  obtain ⟨g, fix, far⟩ := exists_copy t (r.mono Set.sdiff_subset) s Set.disjoint_sdiff_right
  refine ⟨pack (sub Ψ) (move g N), fun θ X x => ?_⟩
  rw [h.mark_pack o (On.mono x (Set.subset_compl_comm.1 d)) (Lies.mono (Lies.image n g) ?_), h.rk_base, inv_mul_eq_div, mark, mark, ← len_move g _ (N ⊔ _)]
  · simp [On.fixed x fix]
  rintro _ ⟨a, m, rfl⟩ i
  by_cases c : a ∈ T
  exacts [d i ((fix a c).symm ▸ c), Set.disjoint_left.1 far i ⟨a, ⟨m, c⟩, rfl⟩]

end Isometric
end SteinbergForms.Canonical.Types

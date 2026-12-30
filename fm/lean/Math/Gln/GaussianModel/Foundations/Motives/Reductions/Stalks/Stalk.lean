import Gln.GaussianModel.Foundations.Motives.Reductions.Stalks.LaxMaps
import Gln.GaussianModel.Foundations.Motives.Reductions.Defs
import Gln.GaussianModel.Foundations.Ultralimits.Quotient

noncomputable section
namespace GaussianFoundations.Motives.Local.Build
open Lin.Sub
open Sheaf hiding len
variable {L : Lin} [World L] [Sheaves L] {ι κ : Type} [Finite ι] [Finite κ]

variable (L) in
structure Stalk where
  lin : Lin
  sites : SiteAction lin
  O : ℝ → lin.Sub Unit
  tw : ℝ → Hom lin lin
  len {ι : Type} [Finite ι] (F : lin.Sub ι) (a : ℝ) : ℝ
  gen {ι : Type} [Finite ι] : L.Sub ι → lin.Sub ι
  loc {ι : Type} [Finite ι] : L.Sheaf ι → lin.Sub ι
  antitone : Antitone O
  tw_O (s t) : tw s (O t) = O (t - s)
  tw_tw {ι : Type} [Finite ι] (s t) (F : lin.Sub ι) : tw t (tw s F) = tw (s + t) F
  tw_gen {ι : Type} [Finite ι] (s) (X : L.Sub ι) : tw s (gen X) = gen X
  act_O (g t) : sites.act g (O t) = O t
  act_tw {ι : Type} [Finite ι] (g s) (F : lin.Sub ι) : sites.act g (tw s F) = tw s (sites.act g F)
  act_loc {ι : Type} [Finite ι] (g) (F : L.Sheaf ι) : sites.act g (loc F) = loc (move g F)
  loc_top {ι : Type} [Finite ι] : loc ⊤ = (O 0).pow ι
  loc_mono {ι : Type} [Finite ι] {F G : L.Sheaf ι} : F ≤ G → loc F ≤ loc G
  loc_map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (F : L.Sheaf ι) : loc (F.map f) = (loc F).map f
  loc_sheaf {ι : Type} [Finite ι] (X : L.Sub ι) : loc (sheaf X) = gen X ⊓ (O 0).pow ι
  len_mono {ι : Type} [Finite ι] {F G : lin.Sub ι} {a} : 0 ≤ a → F ≤ G → len F a ≤ len G a
  len_tw {ι : Type} [Finite ι] (F : lin.Sub ι) {s a} : 0 ≤ s → 0 ≤ a → len (tw s F) a = len F (s + a) - len F s
  len_gen {ι : Type} [Finite ι] {X : L.Sub ι} {a} : 0 ≤ a → Bdl X → len (gen X) a = a * rk X
  len_cut {ι : Type} [Finite ι] (F : lin.Sub ι) {a} : 0 ≤ a → len (F ⊓ (O 0).pow ι ⊔ (O a).pow ι) a = len F a
  len_exact {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {F : lin.Sub ι} {a} :
    0 ≤ a → F ≤ (O 0).pow ι → len (F ⊓ ((O a).pow κ).comap f) a + len (F.map f) a = len F a
  len_act {ι : Type} [Finite ι] (g) (F : lin.Sub ι) (a) : len (sites.act g F) a = len F a
  len_tens {ι κ : Type} [Finite ι] [Finite κ] {S : Set Site} {F : lin.Sub ι} {Y : L.Sub κ} {a} :
    0 ≤ a → S.Countable → sites.Supports S F → On Sᶜ Y → Bdl Y → len (F.tens (gen Y)) a = len F a * rk Y

variable {a s b t : ℝ}

def depth (a : ℝ) : ℝ := if 0 < a then a else 1

theorem depth_pos (a : ℝ) : 0 < depth a := by unfold depth; split <;> simp [*]
theorem depth_eq (p : 0 < a) : depth a = a := by simp [depth, p]

namespace Stalk
variable (R : Stalk L) (F : R.lin.Sub ι)

theorem pow_le (h : s ≤ t) : (R.O t).pow ι ≤ (R.O s).pow ι := fun _ m => mem_pow.2 fun i => R.antitone h (mem_pow.1 m i)

theorem len_inf (p : 0 ≤ a) : R.len (F ⊓ (R.O 0).pow ι) a = R.len F a := by rw [← R.len_cut _ p, inf_right_idem, R.len_cut _ p]

theorem len_sup (p : 0 ≤ a) : R.len (F ⊔ (R.O a).pow ι) a = R.len F a := by
  rw [← R.len_inf _ p, sup_comm, sup_inf_assoc_of_le _ (R.pow_le p), sup_comm, R.len_cut _ p]

theorem len_of_le {F : R.lin.Sub ι} (p : 0 ≤ a) (l : F ≤ (R.O a).pow ι) : R.len F a = 0 := by
  simpa [l] using R.len_exact (1 : Mat ι ι) p (l.trans (R.pow_le p))

theorem len_top (p : 0 ≤ a) : R.len (⊤ : R.lin.Sub ι) a = a * Nat.card ι := by
  rw [← R.len_inf _ p, top_inf_eq, ← R.loc_top, ← sheaf_top, R.loc_sheaf, R.len_inf _ p, R.len_gen p Bdl.top, rk_top]

theorem len_inf_O (p : 0 ≤ s) (l : s ≤ a) : R.len (F ⊓ (R.O s).pow ι) a = R.len F a - R.len F s := by
  have q := sub_nonneg.2 l
  have := R.len_tw (F ⊓ (R.O s).pow ι) p q
  rw [Hom.map_inf, Lax.map_pow, R.tw_O, sub_self, R.len_inf _ q, R.len_tw F p q, R.len_of_le p (inf_le_right (a := F))] at this
  simpa using this.symm

theorem exists_ranked (p : 0 < a) : ∃ (K : Lin) (_ : Ranked K) (φ : Lax R.lin K), IsCut (R.O 0) φ ∧
    ∀ {ι : Type} [Finite ι] (F : R.lin.Sub ι), rk (φ F) = R.len F a / a ∧ ∀ G, (R.O a).pow ι ≤ G → φ (F ⊓ G) = φ F ⊓ φ G := by
  have top : R.len (R.O 0) a = a := by simpa [R.len_top p.le] using R.len_inf (⊤ : R.lin.Sub Unit) p.le
  let Q : Subquot R.lin Unit := ⟨R.O a, R.O 0, (R.antitone p.le).lt_of_not_ge fun l => p.ne' (top.symm.trans (R.len_of_le p.le (by simpa)))⟩
  let r : Prerank Q.lin := ⟨fun Y => R.len (Q.raise Y) a / a, by simp [Q, top, p.ne'], fun f Y => by
    rw [← add_div, Q.raise_inf, Q.raise_comap, Q.raise_bot, Q.raise_map, R.len_sup _ p.le, ← inf_assoc, inf_right_comm, inf_eq_left.2 (Q.raise_le Y),
      R.len_exact f p.le (Q.raise_le Y)], fun l => by gcongr; exact R.len_mono p.le (by simpa)⟩
  refine ⟨r.Quot, inferInstance, r.proj.toLax.comp Q.lax, ⟨Lax.Surjective.comp r.proj_surjective Q.lax_surjective, fun F => ?_, fun f F l => ?_⟩,
    fun F => ⟨?_, fun G l => ?_⟩⟩ <;> simp only [Lax.comp_apply]
  · congr 1; rw [← Q.raise_inj, Q.raise_lax, Q.raise_lax, inf_right_idem]
  · rw [← Hom.map_map]; congr 1
    rw [← Q.raise_inj, Q.raise_map, Q.raise_lax, Q.raise_lax, inf_eq_left.2 l, inf_eq_left.2 (map_le_iff.2 (l.trans (pow_le_comap _ f))),
      Lin.Sub.map_sup, sup_assoc, sup_eq_right.2 (map_le_iff.2 (pow_le_comap _ f))]
  · rw [r.rk_proj]; simp only [r]; rw [Q.raise_lax, R.len_cut _ p.le]
  · rw [← Hom.map_inf]; congr 1
    rw [← Q.raise_inj, Q.raise_inf]; simp only [Q.raise_lax']
    rw [sup_eq_left.2 l, sup_comm, ← sup_inf_assoc_of_le _ l, sup_comm, inf_inf_distrib_right]

theorem exists_sited (p : 0 < a) : ∃ (K : Lin) (_ : Sited K) (φ : Lax R.lin K), IsCut (R.O 0) φ ∧ ∀ {ι : Type} [Finite ι] (F : R.lin.Sub ι),
    (∀ g, perm g (φ F) = φ (R.sites.act g F)) ∧ rk (φ F) = R.len F a / a ∧ ∀ G, (R.O a).pow ι ≤ G → φ (F ⊓ G) = φ F ⊓ φ G := by
  obtain ⟨K, _, φ, c, h⟩ := R.exists_ranked p
  have H g : ∃ χ : Emb K K, ∀ {ι : Type} [Finite ι] (F : R.lin.Sub ι), χ (φ F) = φ (R.sites.act g F) := by
    have r {ι : Type} [Finite ι] (F : R.lin.Sub ι) : rk (φ (R.sites.act g F)) = rk (φ F) := by rw [(h _).1, (h _).1, R.len_act]
    obtain ⟨χ, e⟩ := c.exists_lax (φ.comp (R.sites.act g).toLax) fun e => by simp [r, e]
    refine ⟨toEmb ⟨χ, fun X => ?_⟩ fun f X => ?_, e⟩ <;> obtain ⟨F, l, rfl⟩ := c.exists_le X
    · simp [e, r]
    · change χ _ = (χ _).map f
      rw [← c.map f l, e, e, Lax.comp_apply, Hom.map_map]; exact c.map f (by simpa [R.act_O] using (R.sites.act g).mono l)
  choose χ e using H
  refine ⟨K, { perm := χ, perm_one X := ?_, perm_mul g k X := ?_, exists_fixed X := ?_ }, φ, c, fun F => ⟨fun g => e g F, h F⟩⟩ <;>
    obtain ⟨F, rfl⟩ := c.surjective X
  · rw [e, R.sites.one]
  · rw [e, e, e, R.sites.mul]
  · exact (R.sites.exists_fixed F).imp fun _ m => ⟨m.1, fun g f => by rw [e, m.2 g f]⟩

def quot (a : ℝ) : Lin := (R.exists_sited (depth_pos a)).choose

instance : Sited (R.quot a) := (R.exists_sited (depth_pos a)).choose_spec.choose

def cut (a : ℝ) : Lax R.lin (R.quot a) := (R.exists_sited (depth_pos a)).choose_spec.choose_spec.choose

theorem isCut (a : ℝ) : IsCut (R.O 0) (R.cut a) := (R.exists_sited (depth_pos a)).choose_spec.choose_spec.choose_spec.1

private theorem spec (a : ℝ) : (∀ g, perm g (R.cut a F) = R.cut a (R.sites.act g F)) ∧ rk (R.cut a F) = R.len F (depth a) / depth a ∧
    ∀ G, (R.O (depth a)).pow ι ≤ G → R.cut a (F ⊓ G) = R.cut a F ⊓ R.cut a G :=
  (R.exists_sited (depth_pos a)).choose_spec.choose_spec.choose_spec.2 F

theorem perm_cut (g) : perm g (R.cut a F) = R.cut a (R.sites.act g F) := (R.spec F a).1 g
theorem rk_cut : rk (R.cut a F) = R.len F (depth a) / depth a := (R.spec F a).2.1
theorem cut_inf {G} : (R.O (depth a)).pow ι ≤ G → R.cut a (F ⊓ G) = R.cut a F ⊓ R.cut a G := (R.spec F a).2.2 G
theorem mul_rk_cut (p : 0 < a) : a * rk (R.cut a F) = R.len F a := by rw [rk_cut, depth_eq p, mul_div_cancel₀ _ p.ne']

theorem cut_eq {F G : R.lin.Sub ι} (l : F ≤ G) (e : R.len F (depth a) = R.len G (depth a)) : R.cut a F = R.cut a G :=
  eq_of_le_of_rk_le ((R.cut a).mono l) (by rw [rk_cut, rk_cut, e])

theorem cut_sup : R.cut a (F ⊔ (R.O (depth a)).pow ι) = R.cut a F := (R.cut_eq le_sup_left (R.len_sup F (depth_pos a).le).symm).symm

theorem cut_sheaf (X : L.Sub ι) : R.cut a (R.loc (sheaf X)) = R.cut a (R.gen X) := by rw [R.loc_sheaf, (R.isCut a).inf_top]

theorem rk_cut_gen {X : L.Sub ι} (h : Bdl X) : rk (R.cut a (R.gen X)) = rk X := by
  rw [rk_cut, R.len_gen (depth_pos a).le h, mul_div_cancel_left₀ _ (depth_pos a).ne']

theorem rk_cut_inf (p : 0 < a) (q : 0 ≤ s) (l : s ≤ a) : a * rk (R.cut a F ⊓ (R.cut a (R.O s)).pow ι) = R.len F a - R.len F s := by
  rw [← Lax.map_pow, ← R.cut_inf _ (R.pow_le (by rwa [depth_eq p])), R.mul_rk_cut _ p, R.len_inf_O F q l]

theorem rk_cut_O (q : 0 ≤ t) (l : t ≤ a) : rk (R.cut a (R.O t)) = 1 - t / a := by
  obtain rfl | q := q.eq_or_lt
  · simpa using congrArg rk ((R.isCut a).inf_top (⊤ : R.lin.Sub Unit))
  have p := q.trans_le l
  have := R.rk_cut_inf (⊤ : R.lin.Sub Unit) p q.le l
  field_simp; simpa [R.len_top, p.le, q.le, mul_comm] using this

theorem rk_cut_tens {S : Set Site} {Y : L.Sub κ} (c : S.Countable) (f : R.sites.Supports S F) (y : On Sᶜ Y) (b : Bdl Y) :
    rk ((R.cut a F).tens (R.cut a (R.gen Y))) = rk (R.cut a F) * rk Y := by
  rw [← R.cut_sup F, tens, ← Lax.map_left, ← Lax.map_right, inf_comm, ← R.cut_inf, inf_comm, ← tens, rk_cut, rk_cut,
    R.len_tens (depth_pos a).le c (fun g h => by simp [f g h, R.act_O]) y b, mul_div_right_comm]
  exact fun x m => mem_left.2 fun k => le_sup_right (a := F) (mem_pow.2 fun i => mem_pow.1 m (i, k))

def im₀ (a : ℝ) : Lax (Core.lin L) (R.quot a) where
  toFun F := R.cut a (R.loc F)
  map_top {ι} _ := by simpa [R.loc_top] using (R.isCut a).inf_top (⊤ : R.lin.Sub ι)
  map_bot {ι} _ := rk_eq_zero.1 (by rw [← sheaf_bot, cut_sheaf, R.rk_cut_gen (ι := ι) Bdl.bot, rk_bot])
  le_comap l := (R.cut a).le_comap (by rw [← map_le_iff, ← R.loc_map]; exact R.loc_mono (map_le_iff.2 l))

variable (h : IsLayer a s b)

include h in
theorem rk_cut_tw : b * rk (R.cut b (R.tw s F)) = a * (rk (R.cut a F ⊓ (R.cut a (R.O s)).pow ι) - rk (R.cut a F ⊓ (R.cut a (R.O (s + b))).pow ι)) := by
  obtain ⟨q, p, l⟩ := h
  rw [R.mul_rk_cut _ p, R.len_tw F q p.le, mul_sub, R.rk_cut_inf, R.rk_cut_inf] <;> linarith

include h in
theorem exists_layer₀ : ∃ χ : Lax (R.quot a) (R.quot b), ∀ {ι : Type} [Finite ι] (F : R.lin.Sub ι), χ (R.cut a F) = R.cut b (R.tw s F) :=
  (R.isCut a).exists_lax ((R.cut b).comp (R.tw s).toLax) fun e => mul_left_cancel₀ h.pos.ne' (by simp only [Lax.comp_apply, R.rk_cut_tw _ h, e])

def layer₀ : Lax (R.quot a) (R.quot b) := (R.exists_layer₀ h).choose

theorem layer₀_cut : R.layer₀ h (R.cut a F) = R.cut b (R.tw s F) := (R.exists_layer₀ h).choose_spec F

theorem rk_layer₀ (Z : (R.quot a).Sub ι) :
    b * rk (R.layer₀ h Z) = a * (rk (Z ⊓ (R.cut a (R.O s)).pow ι) - rk (Z ⊓ (R.cut a (R.O (s + b))).pow ι)) := by
  obtain ⟨F, rfl⟩ := (R.isCut a).surjective Z; rw [layer₀_cut, R.rk_cut_tw F h]

theorem excess_stalkLayer_le (X Y : (R.quot a).Sub ι) : exc (R.layer₀ h X) (R.layer₀ h Y) ≤ a / b * exc X Y := by
  have p : 0 < a := by linarith [h.nonneg, h.pos, h.le]
  refine (excess_mono₃ le_rfl ((R.layer₀ h).mono (inf_le_right (a := X)))).trans ?_
  rw [excess_of_ge₂ ((R.layer₀ h).mono inf_le_left), div_mul_eq_mul_div, le_div_iff₀' h.pos, mul_sub, rk_layer₀, rk_layer₀, ← mul_sub]; gcongr
  have := excess_inf_right_le X (X ⊓ Y) ((R.cut a (R.O s)).pow ι)
  rw [excess_of_ge₂ (inf_le_inf_right _ inf_le_left), excess_of_ge₂ inf_le_left, ← excess_eq_rank_sub_rank_inf₂] at this
  linarith [rk_mono (inf_le_inf_right ((R.cut a (R.O (s + b))).pow ι) (inf_le_left : X ⊓ Y ≤ X))]

end Stalk
end GaussianFoundations.Motives.Local.Build

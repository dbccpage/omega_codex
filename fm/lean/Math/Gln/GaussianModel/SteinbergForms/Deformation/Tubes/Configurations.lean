import Gln.GaussianModel.SteinbergForms.Deformation.Tubes.LengthBounds

noncomputable section

namespace SteinbergForms.Deform.Tube

open SteinbergRankThree SteinbergRankThree.Half SteinbergRankThree.Half.Coef Submodule
open SteinbergRankThree.Datum (ℓ)
open Fintype (card)
open scoped Pointwise

variable [SteinbergRankThree.Datum] {𝕜 : Coef} {β I J : Type} {e e' : ℝ}

section

variable {U V W : Type*} [AddCommGroup U] [Module 𝕜.int U] [AddCommGroup V] [Module 𝕜.int V] [AddCommGroup W] [Module 𝕜.int W]
  {ρ : Submodule 𝕜.int (V × W)} {X Y : Submodule 𝕜.int V}

def img (ρ : Submodule 𝕜.int (V × W)) (X : Submodule 𝕜.int V) : Submodule 𝕜.int W := (ρ ⊓ X.comap (.fst ..)).map (.snd ..)

theorem mem_img {y} : y ∈ img ρ X ↔ ∃ x ∈ X, (x, y) ∈ ρ := by simp [img, and_comm]

theorem img_le {Z} : img ρ X ≤ Z ↔ ∀ x ∈ X, ∀ y, (x, y) ∈ ρ → y ∈ Z := by simp only [SetLike.le_def, mem_img]; grind

@[gcongr] theorem img_mono (h : X ≤ Y) : img ρ X ≤ img ρ Y := img_le.2 fun x m _ r => mem_img.2 ⟨x, h m, r⟩

theorem img_sup (h : ∀ x ∈ Y, ∃ y, (x, y) ∈ ρ) : img ρ (X ⊔ Y) ≤ img ρ X ⊔ img ρ Y := img_le.2 fun x m y r => by
  obtain ⟨a, p, b, q, rfl⟩ := mem_sup.1 m
  obtain ⟨z, s⟩ := h b q
  exact mem_sup.2 ⟨y - z, mem_img.2 ⟨a, p, by simpa using sub_mem r s⟩, z, mem_img.2 ⟨b, q, s⟩, by simp⟩

@[simp] theorem img_graph (f : V →ₗ[𝕜.int] W) : img f.graph X = X.map f := by ext; simp [mem_img, eq_comm]

theorem Thin.img (h : Thin X Y e) (ρ : Submodule 𝕜.int (V × W)) : Thin (img ρ X) (img ρ Y) e := ((h.comap _).inf _).map _

def relComp (τ : Submodule 𝕜.int (U × V)) (ρ : Submodule 𝕜.int (V × W)) : Submodule 𝕜.int (U × W) where
  carrier := {p | ∃ y, (p.1, y) ∈ τ ∧ (y, p.2) ∈ ρ}
  zero_mem' := ⟨0, τ.zero_mem, ρ.zero_mem⟩
  add_mem' := fun ⟨y, a, b⟩ ⟨z, c, d⟩ => ⟨y + z, τ.add_mem a c, ρ.add_mem b d⟩
  smul_mem' := fun c _ ⟨y, a, b⟩ => ⟨c • y, τ.smul_mem c a, ρ.smul_mem c b⟩

theorem img_relComp (τ : Submodule 𝕜.int (U × V)) (X) : img (relComp τ ρ) X = img ρ (img τ X) := by
  ext; simp only [mem_img]
  exact ⟨fun ⟨x, m, y, a, b⟩ => ⟨y, ⟨x, m, a⟩, b⟩, fun ⟨y, ⟨x, m, a⟩, b⟩ => ⟨x, m, y, a, b⟩⟩

def relPow (ρ : Submodule 𝕜.int (V × W)) (I : Type) : Submodule 𝕜.int ((I → V) × (I → W)) where
  carrier := {p | ∀ i, (p.1 i, p.2 i) ∈ ρ}
  zero_mem' _ := ρ.zero_mem
  add_mem' a b i := ρ.add_mem (a i) (b i)
  smul_mem' c _ a i := ρ.smul_mem c (a i)

theorem img_relPow : img (relPow ρ I) (pi .univ fun _ => X) = pi .univ fun _ => img ρ X := by
  ext; simp only [mem_img, mem_pi, Set.mem_univ, forall_const, Classical.skolem, forall_and]; rfl

theorem pi_sup (X Y : I → Submodule 𝕜.int V) : (pi .univ fun i => X i ⊔ Y i) = pi .univ X ⊔ pi .univ Y := by
  ext; simp only [mem_sup, mem_pi, Set.mem_univ, forall_const, Classical.skolem, forall_and, funext_iff, Pi.add_apply]

theorem pi_smul (c : 𝕜.int) (X : I → Submodule 𝕜.int V) : (pi .univ fun i => c • X i) = c • pi .univ X := by
  ext; simp only [mem_smul_pointwise_iff_exists, mem_pi, Set.mem_univ, forall_const, Classical.skolem, forall_and, funext_iff, Pi.smul_apply]

end

structure Configuration₂ (𝕜 : Coef) (β : Type) where
  V : Type
  [group : AddCommGroup V]
  [module : Module 𝕜.int V]
  (top bot : Submodule 𝕜.int V)
  sub : β → Submodule 𝕜.int V
  unit : ℝ

attribute [instance] Configuration₂.group Configuration₂.module

namespace Configuration₂

variable (c c' c'' : Configuration₂ 𝕜 β)

structure Maps (ρ : Submodule 𝕜.int (c'.V × c.V)) (Z : Submodule 𝕜.int c.V) (e : ℝ) : Prop where
  le : Z ≤ c.top
  top : ∀ x ∈ c'.top, ∃ y ∈ c.top, (x, y) ∈ ρ
  bot : img ρ c'.bot ≤ Z
  sub (b : β) : img ρ (c'.sub b) ≤ c.sub b ⊔ Z
  thin : Thin Z c.bot e
  onto : Thin c.top (img ρ c'.top ⊔ Z) e

def ConfigurationLe (e : ℝ) : Prop := ∃ ρ Z, Maps c c' ρ Z e

def Near (e : ℝ) : Prop := c.ConfigurationLe c' e ∧ c'.ConfigurationLe c e

abbrev pow (I : Type) : Configuration₂ 𝕜 β := ⟨I → c.V, pi .univ fun _ => c.top, pi .univ fun _ => c.bot, fun b => pi .univ fun _ => c.sub b, Nat.card I * c.unit⟩

variable {c c' c''}

theorem ConfigurationLe.mono (h : c.ConfigurationLe c' e) (l : e ≤ e') : c.ConfigurationLe c' e' :=
  let ⟨ρ, Z, h⟩ := h; ⟨ρ, Z, { h with thin := h.thin.weaken l, onto := h.onto.weaken l }⟩

theorem ConfigurationLe.trans (h : c.ConfigurationLe c' e) (k : c'.ConfigurationLe c'' e') : c.ConfigurationLe c'' (e + e') := by
  obtain ⟨ρ, Z, h⟩ := h
  obtain ⟨τ, Y, k⟩ := k
  have s {X} : img ρ (X ⊔ Y) ≤ img ρ X ⊔ img ρ Y := img_sup fun x m => (h.top x (k.le m)).imp fun _ => And.right
  refine ⟨relComp τ ρ, Z ⊔ img ρ Y, sup_le h.le (img_le.2 fun x m y r => ?_), fun x m => ?_, ?_, fun b => ?_, ?_, h.onto.trans ?_⟩
  · obtain ⟨z, a, b⟩ := h.top x (k.le m)
    simpa using add_mem (h.le (img_le.1 h.bot 0 (zero_mem _) (y - z) (by simpa using sub_mem r b))) a
  · obtain ⟨y, m, a⟩ := k.top x m
    obtain ⟨z, m, b⟩ := h.top y m
    exact ⟨z, m, y, a, b⟩
  · grw [img_relComp, k.bot]; exact le_sup_right
  · grw [img_relComp, k.sub, s, h.sub, sup_assoc]
  · exact add_comm e e' ▸ ((k.thin.img ρ).mono' (sup_comm ..).le h.bot).trans h.thin
  · exact (k.onto.img ρ).mono' (by order) (by grw [img_relComp, s]; order)

theorem ConfigurationLe.pow (h : c.ConfigurationLe c' e) (I : Type) [Fintype I] : (c.pow I).ConfigurationLe (c'.pow I) (card I * e) := by
  obtain ⟨ρ, Z, h⟩ := h
  refine ⟨relPow ρ I, pi .univ fun _ => Z, pi_mono fun _ _ => h.le, fun x m => ?_, ?_, fun b => ?_, by simpa using Thin.pi fun _ : I => h.thin, ?_⟩
  · choose y a b using fun i => h.top (x i) (m i trivial)
    exact ⟨y, fun i _ => a i, b⟩
  · exact img_relPow.trans_le (pi_mono fun _ _ => h.bot)
  · exact img_relPow.trans_le ((pi_mono fun _ _ => h.sub b).trans (pi_sup ..).le)
  · simpa [img_relPow, pi_sup] using Thin.pi fun _ : I => h.onto

theorem Near.symm (h : c.Near c' e) : c'.Near c e := And.symm h

theorem Near.mono (h : c.Near c' e) (l : e ≤ e') : c.Near c' e' := ⟨h.1.mono l, h.2.mono l⟩

theorem Near.trans (h : c.Near c' e) (k : c'.Near c'' e') : c.Near c'' (e + e') := ⟨h.1.trans k.1, add_comm e e' ▸ k.2.trans h.2⟩

theorem Near.pow (h : c.Near c' e) (I : Type) [Fintype I] : (c.pow I).Near (c'.pow I) (card I * e) := ⟨h.1.pow I, h.2.pow I⟩

variable (c c') in
structure Hom (f : c.V →ₗ[𝕜.int] c'.V) : Prop where
  sub_le (b : β) : c.sub b ≤ c.top
  bot_le : c'.bot ≤ c'.top
  top : c.top.map f ≤ c'.top
  bot : c.bot.map f ≤ c'.bot
  sub (b : β) : (c.sub b).map f ⊔ c'.bot = c'.sub b ⊔ c'.bot

theorem Hom.near {f} (h : c.Hom c' f) {t : 𝕜.int} (o : t • c'.top ≤ c.top.map f ⊔ c'.bot) (q : Thin c'.top (t • c'.top ⊔ c'.bot) e)
    (k : Thin (c.top ⊓ c'.bot.comap f) c.bot e) : c.Near c' e := by
  refine ⟨?_, f.graph, c'.bot, h.bot_le, fun x m => ⟨f x, h.top ⟨x, m, rfl⟩, rfl⟩, by simpa using h.bot, fun b => by simp [← h.sub],
    thin_of_le le_rfl q.nonneg, q.mono le_rfl (by simpa)⟩
  let ρ : Submodule 𝕜.int (c'.V × c.V) := c.top.comap (.snd ..) ⊓ c'.bot.comap (f ∘ₗ .snd .. - t • .fst ..)
  have r {x y} : (y, x) ∈ ρ ↔ x ∈ c.top ∧ f x - t • y ∈ c'.bot := .rfl
  have b : img ρ c'.bot ≤ c.top ⊓ c'.bot.comap f := img_le.2 fun y m x p => ⟨p.1, by simpa using add_mem (r.1 p).2 (smul_mem _ t m)⟩
  refine ⟨ρ, _, inf_le_left, fun y m => ?_, b, fun a => ?_, k, (q.comap f).inf c.top |>.mono (le_inf le_rfl (map_le_iff_le_comap.1 h.top)) ?_⟩
  · obtain ⟨_, ⟨x, p, rfl⟩, z, q, e⟩ := mem_sup.1 (o (smul_mem_pointwise_smul _ t _ m))
    exact ⟨x, p, r.2 ⟨p, by simpa [← e]⟩⟩
  · grw [le_sup_left (a := c'.sub a) (b := c'.bot), ← h.sub, img_sup fun y m => ⟨0, r.2 (by simpa using smul_mem _ t m)⟩, b]
    refine sup_le (img_le.2 ?_) le_sup_right
    rintro _ ⟨s, m, rfl⟩ x p
    exact mem_sup.2 ⟨t • s, smul_mem _ t m, x - t • s, ⟨sub_mem p.1 (smul_mem _ t (h.sub_le a m)), by simpa using (r.1 p).2⟩, by simp⟩
  · rintro x ⟨m, p⟩
    obtain ⟨_, ⟨y, p, rfl⟩, z, q, e⟩ := mem_sup.1 p
    exact mem_sup_left (mem_img.2 ⟨y, p, r.2 ⟨m, by simpa [← e]⟩⟩)

theorem Hom.near_of_onto {f} (h : c.Hom c' f) (o : c'.top ≤ c.top.map f ⊔ c'.bot) (k : Thin (c.top ⊓ c'.bot.comap f) c.bot e) : c.Near c' e :=
  h.near (t := 1) (by simpa) (thin_of_le (by simp) k.nonneg) k

theorem Hom.near_sub {f} (h : c.Hom c' f) (o : c'.top ≤ c.top.map f ⊔ c'.bot) (k : Thin c.top c.bot e) : c.Near c' (e - ordLen c'.top c'.bot) :=
  h.near_of_onto o <| (thin_ker f k.fin (map_le_iff_le_comap.1 h.bot)).weaken <| by
    rw [o.antisymm (sup_le h.top h.bot_le), ordLen_sup]; grw [k.le]

theorem le_of_equiv (f : c'.V ≃ₗ[𝕜.int] c.V) (l : c.bot ≤ c.top) (t : ∀ x, f x ∈ c.top ↔ x ∈ c'.top) (z : ∀ x ∈ c'.bot, f x ∈ c.bot)
    (s : ∀ b, ∀ x ∈ c'.sub b, f x ∈ c.sub b) : c.ConfigurationLe c' 0 :=
  ⟨f.graph, c.bot, l, fun x m => ⟨f x, (t x).2 m, rfl⟩, (img_graph _).trans_le (map_le_iff_le_comap.2 z),
    fun b => le_sup_of_le_left ((img_graph _).trans_le (map_le_iff_le_comap.2 (s b))), thin_of_le le_rfl le_rfl,
    thin_of_le (fun y m => mem_sup_left (mem_img.2 ⟨f.symm y, by simpa [← t], by simp⟩)) le_rfl⟩

theorem near_pow_pow (l : c.bot ≤ c.top) {L : Type} (f : J × I ≃ L) : ((c.pow I).pow J).Near (c.pow L) 0 := by
  let g : (L → c.V) ≃ₗ[𝕜.int] J → I → c.V := (LinearEquiv.funCongrLeft _ _ f).trans (.curry ..)
  have k (X : Submodule 𝕜.int c.V) (x) : (g x ∈ pi .univ fun _ => pi .univ fun _ => X) ↔ x ∈ pi .univ fun _ => X := by
    simp [g, ← f.forall_congr_right]
  have k' (X x) := (g.apply_symm_apply x ▸ k X (g.symm x)).symm
  exact ⟨le_of_equiv g (pi_mono fun _ _ => pi_mono fun _ _ => l) (k _) (fun x => (k _ x).2) fun _ x => (k _ x).2,
    le_of_equiv g.symm (pi_mono fun _ _ => l) (k' _) (fun x => (k' _ x).2) fun _ x => (k' _ x).2⟩

variable (c) in
structure Valid : Prop where
  bot : c.bot ≤ c.top
  sub (b : β) : c.sub b ≤ c.top

variable (c c') in
structure Like (B : ℕ) (e : ℝ) : Prop where
  le : c.Valid
  le' : c'.Valid
  pos : 0 < c.unit
  near : ∃ a ∈ Set.Ioc 0 B, ∃ b ∈ Set.Ioc 0 B, a * c.unit = b * c'.unit ∧ (c.pow (Fin a)).Near (c'.pow (Fin b)) (e * (a * c.unit))

variable {B B' : ℕ}

theorem Near.like (h : c.Near c' (e * c.unit)) (l : c.Valid) (l' : c'.Valid) (p : 0 < c.unit) (u : c.unit = c'.unit) : c.Like c' 1 e :=
  ⟨l, l', p, 1, by simp, 1, by simp, by rw [u], by simpa using h.pow (Fin 1)⟩

theorem Like.mono (h : c.Like c' B e) (b : B ≤ B') (l : e ≤ e') : c.Like c' B' e' :=
  let ⟨x, p, y, q, u, n⟩ := h.near
  ⟨h.le, h.le', h.pos, x, ⟨p.1, p.2.trans b⟩, y, ⟨q.1, q.2.trans b⟩, u, n.mono (by have := h.pos; gcongr)⟩

theorem Like.symm (h : c.Like c' B e) : c'.Like c B e :=
  let ⟨x, p, y, q, u, n⟩ := h.near
  ⟨h.le', h.le, pos_of_mul_pos_right (u ▸ mul_pos (mod_cast p.1) h.pos) y.cast_nonneg, y, q, x, p, u.symm, u ▸ n.symm⟩

theorem Like.trans (h : c.Like c' B e) (k : c'.Like c'' B' e') : c.Like c'' (B * B') (e + e') := by
  obtain ⟨a, p, b, q, u, x⟩ := h.near
  obtain ⟨a', p', b', q', u', y⟩ := k.near
  have m {a b} (p : a ∈ Set.Ioc 0 B) (q : b ∈ Set.Ioc 0 B') : a * b ∈ Set.Ioc 0 (B * B') := ⟨mul_pos p.1 q.1, Nat.mul_le_mul p.2 q.2⟩
  refine ⟨h.le, k.le', h.pos, _, m p p', _, m q q', by push_cast; linear_combination a' * u + b * u', ?_⟩
  have f {a b : ℕ} : Fin b × Fin a ≃ Fin (a * b) := (Equiv.prodComm ..).trans finProdFinEquiv
  refine ((near_pow_pow h.le.1 f).symm.trans <| (x.pow _).trans <| (near_pow_pow h.le'.1 f).trans <| (near_pow_pow h.le'.1 finProdFinEquiv).symm.trans <|
    (y.pow _).trans (near_pow_pow k.le'.1 finProdFinEquiv)).mono (le_of_eq ?_)
  simp only [Fintype.card_fin]; push_cast; linear_combination -e' * a' * u

theorem like_pow (l : c.Valid) (p : 0 < c.unit) (b : 0 < B) : c.Like (c.pow (Fin B)) B 0 :=
  ⟨l, ⟨pi_mono fun _ _ => l.1, fun b => pi_mono fun _ _ => l.2 b⟩, p, B, ⟨b, le_rfl⟩, 1, ⟨one_pos, b⟩, by simp,
    by simpa using (near_pow_pow l.1 (.uniqueProd (Fin B) (Fin 1))).symm⟩

end Configuration₂

end SteinbergForms.Deform.Tube

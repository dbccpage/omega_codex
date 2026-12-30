import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.LimitSubmodules.UnitShift

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Prime.Ends
open QuaternionForms hiding len img
open GaussianFoundations GaussianFoundations.Laurent Grand Grand.Variety Filter Model Model.Over
open Grand.Limit (Divisors)
open Yoneda hiding stack blocks along

local notation "I" => ℕ × ℕ × ℕ
local notation "Cv" => Grand.Limit.IsConvex

variable {P ρ α σ τ : Type} [Divisors P] [Fintype ρ] [DecidableEq ρ] [Fintype α] [Fintype σ] [Fintype τ] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {S : Set Site}

theorem exists_fixing {β : Type} [MulAction 𝔖 β] [Nominal β] (J : Site ↪ Site) (c : S.Countable) (apart : Disjoint (.range J) S) {y : β} (off : Lies Sᶜ y) :
    ∃ g : 𝔖, (∀ s ∈ S, g s = s) ∧ QuaternionForms.move J y = g • y := by
  classical
  obtain ⟨U, out, few, on⟩ := off.exists_countable
  rw [Set.disjoint_left] at apart
  obtain ⟨g, e⟩ := Site.exists_extend (c.union few) (f := fun s => if s ∈ S then s else J s) fun a _ b _ => by have := J.injective; clear * - apart this; grind
  exact ⟨g, fun s m => by simp [e s (.inl m), m], move_eq J on fun s m => by simp [e s (.inr m), show s ∉ S from out m]⟩

theorem exists_inner (γ : 𝔖) (x : α → Y.flat.Fn) : ∃ θ : Y.flat.Fnˣ, θ.1 ∈ Y.wideSec 0 ∧ θ⁻¹.1 ∈ Y.wideSec 0 ∧ ∀ i, γ • x i = θ * x i * θ⁻¹.1 :=
  (exists_mover (γ : Site ≃ Site).toEmbedding fun (_ : Unit) => x).imp fun _ => .imp_right (.imp_right fun e i => (move_eq (g := γ) _ (Nominal.lies (x i)) fun _ _ => rfl).symm.trans (e () i))

variable {V : Wide Y H} [∀ a, IsLat Y.flat.C (V.obj a)] (K : ∀ a, Submodule Y.flat.Cᵐᵒᵖ (V.obj a))

def IsWide : Prop := ∀ ⦃a b : Deg H⦄ ⦃s⦄, s ∈ Y.wideSec ↑(b - a) → K a ≤ (K b).comap (nearSectionMul V a b s)

omit [∀ a, IsLat Y.flat.C (V.obj a)] in
theorem wideMul_add {a b : Deg H} {s t} (p : s ∈ Y.wideSec ↑(b - a)) (q : t ∈ Y.wideSec ↑(b - a)) : nearSectionMul V a b (s + t) = nearSectionMul V a b s + nearSectionMul V a b t := by
  rw [nearSectionMul, Y.wide.of_add p q, map_add]; rfl

omit [∀ a, IsLat Y.flat.C (V.obj a)] in
theorem wideMul_self_one (a : Deg H) : nearSectionMul V a a 1 = 1 := by rw [nearSectionMul, sub_self, Tests.Filtration.of_one, RamanujanBound.GrMod.act_one]; rfl

theorem self_mem {s} (a : Deg H) (m : s ∈ Y.wideSec 0) : s ∈ Y.wideSec ↑(a - a) := by rwa [sub_self]

variable (V) in
def IsDense (a b : Deg H) : Prop := ∀ (J : Site ↪ Site) {A B t}, Submodule.FG B → t ∈ Y.wideSec ↑(b - a) →
  (∀ s : I → Y.Ring, (∀ q, s q ∈ Y.all.sec ↑(b - a)) → Submodule.map (nearSectionMul V a b (QuaternionForms.move J (Y.seq s))) A ≤ B) → A.map (nearSectionMul V a b (QuaternionForms.move J t)) ≤ B

variable (S) (deg : ρ → Deg H) (u : Deg H) (x : α → α → Matrix ρ ρ Y.flat.Fn) (o : α)

def roots (g : Deg H) (r : ρ) : Submodule Y.flat.Cᵐᵒᵖ (V.obj (g + deg r)) := (solved K (g + deg ·) (g + deg · + u) x o).map (.proj r)

def germ (g c : Deg H) : Submodule Y.flat.Cᵐᵒᵖ (V.obj c) :=
  K c ⊔ ⨆ t : {t : ρ × Y.flat.Fn // t.2 ∈ Y.wideSec ↑(c - (g + deg t.1)) ∧ Lies Sᶜ t.2}, (roots K deg u x o g t.1.1).map (nearSectionMul V _ c t.1.2)

structure IsSystem : Prop where
  wide : IsWide K
  count : S.Countable
  mem (j i r s) : x j i r s ∈ Y.wideSec ↑(deg r + u - deg s)
  lies (j i r s) : Lies S (od (x j i r s))

variable {K S deg u x o} {g c w : Deg H} {t : Y.flat.Fn} {r : ρ}

omit [∀ a, IsLat Y.flat.C (V.obj a)] in
theorem mem_germ {v} (m : v ∈ roots K deg u x o g r) (k : t ∈ Y.wideSec ↑(c - (g + deg r))) (off : Lies Sᶜ t) : nearSectionMul V _ c t v ∈ germ S K deg u x o g c :=
  Submodule.mem_sup_right (Submodule.mem_iSup_of_mem ⟨(r, t), k, off⟩ ⟨v, m, rfl⟩)

namespace IsSystem
variable (h : IsSystem S K deg u x)
include h

theorem near (g j i r s) : od (x j i r s) ∈ Y.wideSec ↑(g + deg r + u - (g + deg s)) := auxMap_mem (by rw [add_assoc, add_sub_add_left_eq_sub]; exact h.mem ..)

theorem keeps {a b : Deg H} (m : t ∈ Y.wideSec ↑(b - a)) (off : Lies Sᶜ t) : germ S K deg u x o g a ≤ (germ S K deg u x o g b).comap (nearSectionMul V a b t) :=
  sup_le ((h.wide m).trans (Submodule.comap_mono le_sup_left)) <| iSup_le fun s => by
    rintro _ ⟨v, k, rfl⟩
    rw [Submodule.mem_comap, wideMul_wideMul_apply V s.2.1 m]; exact mem_germ k (Y.wide.mul_mem_sub s.2.1 m) ((lying _ _).mul_mem off s.2.2)

theorem roots_keeps {g' : Deg H} (m : t ∈ Y.wideSec ↑(g' - g)) (comm : ∀ j i r s, od (x j i r s) * t = t * od (x j i r s)) {v} : v ∈ roots K deg u x o g r →
    nearSectionMul V _ _ t v ∈ roots K deg u x o g' r := by
  rintro ⟨_, sol, rfl⟩
  obtain ⟨v, k, rfl⟩ := (mem_solved ..).1 sol
  have a (r) : t ∈ Y.wideSec ↑(g' + deg r - (g + deg r)) := by rwa [add_sub_add_right_eq_sub]
  refine ⟨_, (mem_solved ..).2 ⟨fun i s => nearSectionMul V _ _ t (v i s), fun j r => ?_, rfl⟩, rfl⟩
  have b : t ∈ Y.wideSec ↑(g' + deg r + u - (g + deg r + u)) := by rw [add_sub_add_right_eq_sub]; exact a r
  simpa only [Submodule.mem_comap, map_sum, wideMul_wideMul_apply V (h.near ..) b, wideMul_wideMul_apply V (a _) (h.near ..), comm] using h.wide b (k j r)

theorem germ_le (J : Site ↪ Site) (apart : Disjoint (.range J) S) {B} (fg : Submodule.FG B) (rel : K c ≤ B)
    (k : ∀ r t, t ∈ Y.wideSec ↑(c - (g + deg r)) → (roots K deg u x o g r).map (nearSectionMul V _ c (QuaternionForms.move J t)) ≤ B) : germ S K deg u x o g c ≤ B := by
  have up : mass (germ S K deg u x o g c) ≤ mass (germ S K deg u x o g c ⊓ B) := le_of_forall_lt fun ε lt => by
    rw [germ, ← iSup_option_elim] at lt
    obtain ⟨s, lt⟩ := Yoneda.exists_finite _ lt
    let f (i : s) : Y.flat.Fn := i.1.elim 0 (·.1.2)
    obtain ⟨γ, fix, e⟩ := exists_fixing J h.count apart (y := f) (lies_pi.2 (by rintro ⟨_ | t, _⟩; exacts [.of_fixed smul_zero, t.2.2]))
    obtain ⟨θ, p, q, conj⟩ := exists_inner γ (Sum.elim f fun i : α × α × ρ × ρ => od (x i.1 i.2.1 i.2.2.1 i.2.2.2))
    have inj : (nearSectionMul V c c θ).ker = ⊥ := LinearMap.ker_eq_bot_of_inverse (g := nearSectionMul V c c θ⁻¹.1) <| LinearMap.ext fun v =>
      (wideMul_wideMul_apply V (self_mem c p) (self_mem c q) v).trans (by rw [θ.inv_mul, wideMul_self_one]; rfl)
    rw [← Yoneda.mass_map (nearSectionMul V c c θ), inj, inf_bot_eq, show mass ⊥ = 0 by simp [mass], add_zero, Submodule.map_iSup] at lt
    refine lt.trans_le (Yoneda.mass_mono (iSup_le ?_))
    rintro ⟨_ | t, i⟩
    · exact (Submodule.map_le_iff_le_comap.2 (h.wide (self_mem c p))).trans (le_inf le_sup_left rel)
    rintro _ ⟨_, ⟨v, m, rfl⟩, rfl⟩
    replace m := h.roots_keeps (self_mem g p) (fun j i r s => (Units.eq_mul_inv_iff_mul_eq _).1 (((h.lies ..).fixed fix).symm.trans (conj (.inr (j, i, r, s))))) m
    have val : QuaternionForms.move J t.1.2 * θ = θ * t.1.2 := (Units.eq_mul_inv_iff_mul_eq _).1 <|
      ((map_move J (fun f : s → Y.flat.Fn => f ⟨_, i⟩) (fun _ _ => rfl) f).symm.trans (congrFun e _)).trans (conj (.inl ⟨_, i⟩))
    rw [wideMul_wideMul_apply V t.2.1 (self_mem c p), ← val, ← wideMul_wideMul_apply V (self_mem _ p) (move_mem J t.2.1)]
    exact ⟨mem_germ m (move_mem J t.2.1) ((lies_move J (Nominal.lies _)).mono (Set.image_univ.trans_le apart.subset_compl_right)), k _ _ t.2.1 ⟨_, m, rfl⟩⟩
  obtain ⟨p, e⟩ := exists_ker_eq fg
  exact (eq_zero_of_null (((ENNReal.toReal_eq_zero_iff _).1 (le_antisymm ((Yoneda.mass_sub inf_le_left).ge.trans (sub_nonpos.2 up)) ENNReal.toReal_nonneg)).resolve_right
    (Rk_finite _ _)) (inf_le_right.trans e.ge)).trans e.le

theorem mono (cv : Cv w.1) {n : ℕ} {g'} (eq : g + n • w = g') (k : ∀ r, letI D := c - (g' + deg r); D = 0 ∨ (∀ t ∈ Y.wideSec ↑(c - (g + deg r)), t = 0) ∨
    Cv (D - d • w).1 ∧ ∀ a, Cv (g' - a).1 → IsDense V (a + deg r) c) {B} (fg : Submodule.FG B) (le : germ S K deg u x o g' c ≤ B) : germ S K deg u x o g c ≤ B := by
  obtain ⟨J, apart⟩ := exists_avoid h.count
  have off (t : Y.flat.Fn) : Lies Sᶜ (QuaternionForms.move J t) := (lies_move J (Nominal.lies _)).mono (Set.image_univ.trans_le apart.subset_compl_right)
  have root {g g' t r v} (m : t ∈ Y.wideSec ↑(g' + deg r - (g + deg r))) := h.roots_keeps (g := g) (g' := g') (o := o) (r := r) (v := v) (move_mem J (by rwa [add_sub_add_right_eq_sub] at m))
    fun j i r s => Apart.commute ⟨S, h.lies j i r s, off t⟩
  refine h.germ_le J apart fg (le_sup_left.trans le) fun r t m => ?_
  obtain k | k | ⟨k, dense⟩ := k r
  · obtain rfl := sub_eq_zero.1 k
    rintro _ ⟨v, i, rfl⟩
    simpa only [wideMul_self_one] using! le (mem_germ (S := S) (root m i) (self_mem _ (Y.wide.one le_rfl)) (.of_fixed smul_one))
  · simp [k _ (move_mem J m)]
  clear * - cv eq k dense root off m fg le
  induction n generalizing g t with
  | zero => obtain rfl : g = g' := by simpa using eq
            rintro _ ⟨v, i, rfl⟩; exact le (mem_germ i (move_mem J m) (off _))
  | succ n ih => ?_
  have many (n : ℕ) : Cv (n • w).1 := (convex P).Convex.nsmul_mem cv n
  replace k : Cv (c - (g + w + deg r) - d • w).1 := (show c - (g' + deg r) - d • w + n • w = c - (g + w + deg r) - d • w by rw [← eq]; module) ▸ k.add (many n)
  refine dense g (by rw [← eq, add_sub_cancel_left]; exact many _) J fg m fun s mem => ?_
  obtain ⟨z, div⟩ := Products.Lat.exists_divides (Y := Y) cv
  have e : (c - (g + w + deg r) - d • w).1 + d • w.1 = (c - (g + w + deg r)).1 := sub_add_cancel ..
  choose b low sum using fun q => div.out k (s q) (by rw [e, ← Submodule.coe_add, show c - (g + w + deg r) + w = c - (g + deg r) by abel]; exact mem q)
  rw [e] at low
  have p (j) : Y.steady (z j) ∈ Y.wideSec ↑(g + w + deg r - (g + deg r)) := by rw [add_sub_add_right_eq_sub, add_sub_cancel_left]; exact steady_mem (div.mem j)
  have q (j) : Y.seq (b · j) ∈ Y.wideSec ↑(c - (g + w + deg r)) := Free.seq_mem (low · j) (e ▸ Divisors.add_mem k (many d))
  rw [show Y.seq s = ∑ j, Y.seq (b · j) * Y.steady (z j) by
    simp only [steady_apply, ← map_mul, ← map_sum]; exact congrArg _ (funext fun q => by simp only [← sum q, Finset.sum_apply, Pi.mul_apply, Subring.mem_center_iff.1 (z _).2])]
  rintro _ ⟨v, i, rfl⟩
  refine (Finset.sum_induction _ (fun t => t ∈ Y.wideSec ↑(c - (g + deg r)) ∧ nearSectionMul V _ c (moveHom J t) v ∈ B) (fun _ _ a b => ⟨add_mem a.1 b.1, ?_⟩)
    ⟨zero_mem _, by rw [map_zero]; simp⟩ fun j _ => ⟨Y.wide.mul_mem_sub (p j) (q j), ?_⟩).2
  · erw [map_add, wideMul_add (move_mem J a.1) (move_mem J b.1)]; exact add_mem a.2 b.2
  erw [map_mul, ← wideMul_wideMul_apply V (move_mem J (p j)) (move_mem J (q j))]; exact ih (by rw [← eq]; module) _ (q j) ⟨_, root (p j) i, rfl⟩

end IsSystem

set_option maxHeartbeats 800000 in
variable (S deg u x o g) in
open Classical in
theorem exists_solutionSpan (a : τ → Deg H) (b : σ → Deg H) {s} (m : IsNear a b s) : letI e := Sum.elim (fun p : α × ρ => g + deg p.2) a
    ∃ (γ : Type) (t : γ → _), (∀ i, IsNear e b (t i)) ∧ ∀ (V : Wide Y H) [∀ a, IsLat Y.flat.C (V.obj a)] (Q : ∀ a, Module.End Y.flat.Cᵐᵒᵖ (V.obj a)),
      excess (Q · |>.ker) b ((nearSectionBlockMap V (fun _ => .id) a b s).range ⊔ .pi .univ (germ S (Q · |>.ker) deg u x o g <| b ·)) =
        mass (solutionSpan V Q e (fun p : α × ρ => g + deg p.2 + u) b (fun j => Sum.elim (fun i => od (x j.1 i.1 j.2 i.2)) 0) t) := by
  let t (k : Option (Σ j, {t : ρ × Y.flat.Fn // t.2 ∈ Y.wideSec ↑(b j - (g + deg t.1)) ∧ Lies Sᶜ t.2})) (j : σ) : α × ρ ⊕ τ → Y.flat.Fn :=
    k.elim (Sum.elim 0 (s j)) fun k i => if j = k.1 ∧ i = .inl (o, k.2.1.1) then k.2.1.2 else 0
  refine ⟨_, t, ?_, fun V _ Q => ?_⟩
  · rintro (_ | k) j i
    · cases i; exacts [zero_mem _, m ..]
    dsimp only [t, Option.elim]; split; exacts [by obtain ⟨rfl, rfl⟩ := ‹_ ∧ _›; exact k.2.2.1, zero_mem _]
  have first (v) : nearSectionBlockMap V Q (Sum.elim (fun p : α × ρ => g + deg p.2) a) b (t none) v = LinearMap.piMap (Q <| b ·) (nearSectionBlockMap V (fun _ => .id) a b s (v <| .inr ·)) :=
    funext fun j => by simp [nearSectionBlockMap_apply, t]
  have next (k v) : nearSectionBlockMap V Q (Sum.elim (fun p : α × ρ => g + deg p.2) a) b (t (some k)) v =
      LinearMap.piMap (Q <| b ·) (Pi.single k.1 (nearSectionMul V (g + deg k.2.1.1) _ k.2.1.2 (v (.inl (o, k.2.1.1))))) := funext fun j => by
    rw [nearSectionBlockMap_apply, Fintype.sum_eq_single (.inl (o, k.2.1.1)) fun _ n => by simp [t, n]]
    obtain rfl | n := eq_or_ne j k.1
    exacts [by simp [t], by simp [t, n]]
  have ker (v) : v ∈ (nearSectionBlockMap V Q (Sum.elim (fun p : α × ρ => g + deg p.2) a) (fun p : α × ρ => g + deg p.2 + u) fun j => Sum.elim (fun i => od (x j.1 i.1 j.2 i.2)) 0).ker ↔
      ∀ j r, ∑ i, ∑ s, nearSectionMul V (g + deg s) (g + deg r + u) (od (x j i r s)) (v (.inl (i, s))) ∈ (Q _).ker := by
    simp [-map_sum, funext_iff, nearSectionBlockMap_apply, Fintype.sum_prod_type]
  rw [excess, show Submodule.pi _ (fun j => (Q (b j)).ker) = (LinearMap.piMap (Q <| b ·)).ker by ext; simp [funext_iff], ← Rk.map_bot, ← Submodule.iSup_map_single]
  refine congrArg mass (le_antisymm (Submodule.map_le_iff_le_comap.2 (sup_le ?_ (iSup_le fun j => Submodule.map_le_iff_le_comap.2 (sup_le (fun v m => ?_) (iSup_le fun k => ?_))))) (iSup_le ?_))
  · rintro _ ⟨v, rfl⟩; exact Submodule.mem_iSup_of_mem none ⟨Sum.rec 0 v, (ker _).2 (by simp), first _⟩
  · rw [Submodule.mem_comap, Submodule.mem_comap]
    refine bot_le (α := Submodule Y.flat.Cᵐᵒᵖ (∀ j, V.obj (b j))) ((Submodule.mem_bot _).2 (funext fun i => ?_))
    obtain rfl | n := eq_or_ne i j
    exacts [by simpa using m, by simp [n]]
  · rintro _ ⟨_, ⟨_, m, rfl⟩, rfl⟩
    obtain ⟨v, sol, rfl⟩ := (mem_solved ..).1 m
    obtain ⟨y, val⟩ : ∃ y : ∀ i, V.obj (Sum.elim (fun p : α × ρ => g + deg p.2) a i), ∀ i s, y (.inl (i, s)) = v i s := ⟨fun | .inl p => v p.1 p.2 | .inr _ => 0, fun _ _ => rfl⟩
    rw [Submodule.mem_comap, Submodule.mem_comap, solutionSpan]
    exact Submodule.mem_iSup_of_mem (some ⟨j, k⟩) (Submodule.mem_map.2 ⟨y, (ker y).2 (by simpa only [val] using sol), by rw [next, val]; rfl⟩)
  rintro (_ | k) _ ⟨v, m, rfl⟩
  exacts [⟨_, Submodule.mem_sup_left ⟨_, rfl⟩, (first v).symm⟩, ⟨_, Submodule.mem_sup_right (Submodule.mem_iSup_of_mem k.1
    ⟨_, mem_germ ⟨_, (mem_solved ..).2 ⟨fun i s => v (.inl (i, s)), (ker v).1 m, rfl⟩, rfl⟩ k.2.2.1 k.2.2.2, rfl⟩), (next k v).symm⟩]

end FormsAsCovers.Summit.Prime.Ends

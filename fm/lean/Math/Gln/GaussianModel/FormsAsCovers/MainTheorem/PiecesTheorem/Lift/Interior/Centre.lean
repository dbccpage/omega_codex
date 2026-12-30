import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Conclusion.GenericHypotheses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Interior.FactorSection
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Interior.SpanningHypotheses

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.Interior
open CategoryTheory GaussianFoundations.Laurent QuaternionForms Filter Finset Model Model.Over
open Grand.Limit (Divisors)
open Products (GradedSubmodules Shifted)
open Products.Rough (ex dm HasLengths ex_eq dim_map_eq_sub_dim_inf_ker dim_submodule_mono convex_of convex_add convex_smul convex_nsmul)
open Transport (IsAmple)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {a b c e o : Deg H} {s t : Y.Ring}

local notation "𝐡" => Tests.Space.polar H
local notation "Cvx" => Grand.Limit.IsConvex

open Grand Grand.Variety Topology Yoneda
open FormsAsCovers.Summit.Products.Lat (Stage)

variable {F : Products.Lat.Frame ι X H} {W : Stage F} {S : Products.Generic.Site W} {σ : ∀ n, Sect (W.Y n) H} {δ : ℝ}

variable (F) in
def twists : AddSubmonoid (ι → Deg H) where
  carrier := {ν | F.Tiny ν ∧ ∀ n, Cvx (ν n).1 ∧ 0 ≤ ν n}
  zero_mem' := ⟨(F.near_deg 0).congr (by simp), fun _ => ⟨(convex P).Convex.zero_mem, le_rfl⟩⟩
  add_mem' x y := ⟨Products.Lat.Frame.Tiny.add x.1 y.1, fun n => ⟨(x.2 n).1.add (y.2 n).1, add_nonneg (x.2 n).2 (y.2 n).2⟩⟩

variable (F) in
def degree (n : ι) : Products.Lat.Point →+ Deg H := ⟨⟨(F.deg · n), by simp [Products.Lat.Frame.deg]⟩, (F.deg_add · · n)⟩

variable (F) in
def rows : AddSubmonoid (Products.Lat.Point × twists F × Deg H) where
  carrier := {r | 0 ≤ r.2.2 ∧ ∀ n, Cvx (degree F n r.1 + r.2.2).1}
  zero_mem' := ⟨le_rfl, fun _ => convex_of (a := 0) (convex P).Convex.zero_mem (by simp)⟩
  add_mem' x y := ⟨add_nonneg x.1 y.1, fun n => convex_add (x.2 n) (y.2 n) (by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel)⟩

def point : rows F →+ Products.Lat.Point := ⟨⟨(·.1.1), rfl⟩, fun _ _ => rfl⟩
def tiny : rows F →+ twists F := ⟨⟨(·.1.2.1), rfl⟩, fun _ _ => rfl⟩
def twoFactorBound : rows F →+ Deg H := ⟨⟨(·.1.2.2), rfl⟩, fun _ _ => rfl⟩
def term (n : ι) : twists F →+ Deg H := ⟨⟨(·.1 n), rfl⟩, fun _ _ => rfl⟩
def value (n : ι) : rows F →+ Deg H := (degree F n).comp point + (term n).comp tiny + twoFactorBound

theorem value_eq (n) (r : rows F) : value n r = degree F n (point r) + term n (tiny r) + twoFactorBound r := rfl
theorem convex_term (n) (ν : twists F) : Cvx (term n ν).1 := (ν.2.2 n).1
theorem convex_value (n) (r : rows F) : Cvx (value n r).1 := convex_add (r.2.2 n) (convex_term n (tiny r)) (add_right_comm ..)
theorem convex_flat (n g) (ν : twists F) : Cvx (degree F n g + term n ν).1 := (F.convex_deg g n).add (convex_term n ν)

def IsWide (ν : twists F) : Prop := ∀ n, IsAmple (X.self.all.rich H) (term n ν)

variable (S δ) in
def IsEven (N : ℕ) (p g : Products.Lat.Point) : Prop := ∀ ν ξ : twists F, IsWide ν →
  ∀ᶠ n in F.𝒰, ∀ V : View S n, IsRound V.V.inner (degree F n p + term n ν) (degree F n g + term n (N • ν + ξ)) (δ * V.w)

theorem IsRound.mono {B : Ground} {A : B.Tame tripleUltrafilter} {R : Inner Y H A} {ε} (h : IsRound R e a δ) (l : δ ≤ ε) : IsRound R e a ε := fun 𝔸 _ eq => (h 𝔸 eq).trans l

theorem exists_inner (d : ℕ) : ∃ C : ℕ, ∀ {P ι : Type} [Divisors P] {X : Summit.Model P d} {H} {F : Products.Lat.Frame ι X H} {W : Stage F} {S : Products.Generic.Site W} {ρ σ δ D g}
    {p b : rows F} {κ : twists F}, Commute ρ σ → 0 < δ → IsWide (tiny p) → (∀ n, Cvx (Sect.e (σ n)).1 ∧ Cvx (degree F n g + term n κ - (σ n).e).1) → twoFactorBound (b + (2 * C) • p) ≤ D →
    (∀ j ≤ 2 * C, letI x := g + point (b + j • p); SplitsRowsNear S (ρ * σ) x δ (fun _ => D) ∧ Parts S σ ρ x δ) →
    ∀ᶠ n in F.𝒰, ∀ (V : View S n) (Q : Face V.o (V.odd.ker (ρ n)) V.Z), letI a := degree F n g + term n κ + value n (b + C • p)
      (∀ j ≤ 2 * C, IsRound Q.inner (degree F n (point p) + term n (tiny p)) (degree F n (g + point (b + j • p)) + term n (κ + tiny (b + j • p))) (δ * V.w)) →
      (∀ J : Face V.o (V.odd.ker (ρ n * σ n)) V.Z, IsRound J.inner (value n p) a (C * (δ * V.w))) ∧
        ∀ J : Face V.o (V.odd.rest (ρ n) (σ n)) V.Z, IsRound J.inner (value n p - twoFactorBound p) (a - twoFactorBound (b + C • p)) (C * (δ * V.w)) := by
  refine (exists_round d).imp fun C key P ι _ X H F W S ρ σ δ D g p b κ comm pos wide low le h => ?_
  let a (j : ℕ) n := degree F n (g + point (b + j • p)) + term n (κ + tiny (b + j • p))
  filter_upwards [eventually_halved (Γ := Iic (2 * C)) (a := a) fun j m => ⟨h j (mem_Iic.1 m), near_tiny (κ + tiny (b + j • p)).2.1 _⟩] with n halved V Q even
  have row {i : ℤ} (l : |i| ≤ C) : ∃ j ≤ 2 * C, a C n + i • (degree F n (point p) + term n (tiny p)) = a j n ∧ twoFactorBound (b + C • p) + i • twoFactorBound p = twoFactorBound (b + j • p) := by
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, i = j - C := ⟨(i + C).toNat, by have := abs_le.1 l; omega⟩
    refine ⟨j, by have := abs_le.1 l; omega, ?_, ?_⟩ <;> simp only [a, map_add, map_nsmul] <;> module
  obtain ⟨rest, inner⟩ := (key (a := a C n) (p := degree F n (point p) + term n (tiny p)) Q (halved V (low n).1 fun j _ => convex_add (low n).2 (convex_flat n (point (b + j • p))
    (tiny (b + j • p))) (by simp only [a, map_add]; abel)) (congrFun comm n) (mul_pos pos V.pos) (convex P).Convex.zero_mem
    (add_comm (term n (tiny p)) _ ▸ (wide n).add (F.convex_deg (point p) n)) fun i l => by
      obtain ⟨j, m, e, -⟩ := row l
      rw [e, add_zero]; exact ⟨mem_image_of_mem _ (mem_Iic.2 m), convex_flat n _ _, even j m⟩)
  refine ⟨fun J => ?_, fun J => by convert rest J using 1 <;> rw [value_eq] <;> simp only [a, map_add, add_sub_cancel_right]; abel⟩
  convert inner J (twoFactorBound (b + C • p)) (twoFactorBound p) p.2.1 (convex_value n p) (fun i l => by
      obtain ⟨j, m, e, f⟩ := row l
      rw [e, f]
      exact ⟨⟨(b + j • p).2.1, le.trans' (by simp only [map_add, map_nsmul]; gcongr; exact p.2.1)⟩,
        convex_add (convex_flat n g κ) (convex_value n (b + j • p)) (by rw [value_eq]; simp only [a, map_add]; abel)⟩) using 1
  · rfl
  rw [value_eq]; simp only [a, map_add]; abel

theorem exists_middle (d : ℕ) : ∃ C : ℕ, ∀ {P ι : Type} [Divisors P] {X : Summit.Model P d} {H} {F : Products.Lat.Frame ι X H} {W : Stage F} {S : Products.Generic.Site W} {σ δ D N g}
    {p b : rows F} {κ : twists F}, 0 < δ → IsWide (tiny p) → (∀ n, Cvx (Sect.e (σ n)).1 ∧ Cvx (degree F n g + term n κ - (σ n).e).1) → twoFactorBound (b + (2 * C) • p) ≤ D →
    (∀ j ≤ 2 * C, letI x := g + point (b + j • p); SplitsRowsNear S σ x δ (fun _ => D) ∧ IsEven S δ N (point p) x) →
    ∀ᶠ n in F.𝒰, ∀ (V : View S n) (J : Face V.o (V.odd.ker (1 * σ n)) V.Z), IsRound J.inner (value n p) (degree F n g + term n (κ + N • tiny p) + value n (b + C • p)) (C * (δ * V.w)) := by
  refine (exists_inner d).imp fun C key P ι _ X H F W S σ δ D N g p b κ pos wide low le h => ?_
  filter_upwards [key (κ := κ + N • tiny p) (.one_left σ) pos wide (fun n => (low n).imp_right (convex_add · (convex_term n (N • tiny p)) (by rw [map_add]; abel))) le
    fun j m => ⟨(one_mul σ).symm ▸ (h j m).1, (h j m).1.parted⟩, (Set.finite_Iic _).eventually_all.2 fun j m => (h j m).2 _ (κ + tiny (b + j • p)) wide] with n key even V
  exact (key V V.V fun j m => by rw [add_comm κ, add_assoc]; exact even j m V).1

set_option maxHeartbeats 1600000 in
theorem exists_centre (d o T q L : ℕ) [NeZero d] : ∃ M R : ℕ, ∃ C > (0 : ℝ), ∀ {P ι : Type} [Divisors P] {X : Summit.Model P d} {H} {F : Products.Lat.Frame ι X H} {W : Stage F}
    {S : Products.Generic.Site W} {σ δ D N s t b K} {c e g : rows F} {κ : twists F}, 0 < δ → IsWide (tiny g) → L ⊔ Summit.Generic.reach d ≤ K →
    (∀ n, Cvx (Sect.e (σ n)).1 ∧ Cvx (degree F n s + term n κ - (σ n).e).1) → point c + t = s + b + M • point (e + g) → (∀ n, Cvx (degree F n b + twoFactorBound c).1) →
    twoFactorBound (c + R • (e + g)) ≤ D → (∀ i ≤ R, ∀ j ≤ R, letI x := s + b + point (i • e + j • g); SplitsRowsNear S σ x δ (fun _ => D) ∧ IsEven S δ N (point (e + g)) x) →
    ∀ᶠ n in F.𝒰, ∀ (V : View S n) (J : Face V.o (V.odd.ker (1 * σ n)) V.Z) {Q : (W.Y n).Mod H} (π : Q ⟶ J.Q) {x : Bool → _}, IsRegular Q → (∀ a, Function.Surjective (π.app a)) →
      Cvx V.o.1 → (∀ i, letI a := Lift.steps d i • value n g; Products.Lat.Divides (W.Y n) (x i) a (d • a.1)) →
      ∃ v Ξ, Lift.IsCentre J.inner (degree F n t) v o T q K x (value n g) (value n (e + g)) (value n c) Ξ (C * (δ * V.w)) ∧ ∀ k ≤ L, k • value n e ∈ Ξ ∧ k • value n g ∈ Ξ ∧
        ∀ j ≤ L, k • value n e + j • value n g ∈ Ξ := by
  obtain ⟨C, middle⟩ := exists_middle d
  obtain ⟨A, steps⟩ := Finite.exists_le (Lift.steps d)
  obtain ⟨B, hB⟩ : ∃ B, B = d * A + o + T + A + L + Summit.Generic.reach d := ⟨_, rfl⟩
  refine ⟨d * A + o + C, B + (d + 1) * q + 2 * C, (d + 2) ^ ((d + 1) * q) * (2 * (C + 2 * (d + 2))), by positivity, ?_⟩
  intro P ι _ X H F W S σ δ D N s t b K c e g κ pos wide big low eq cv le h
  classical
  let r (i j : ℕ) : rows F := ⟨(b, tiny c, twoFactorBound c), c.2.1, cv⟩ + (i • e + j • g)
  let a n i j := degree F n s + term n (κ + N • tiny (e + g)) + value n (r i j)
  have step i j (k : ℕ) : r i j + k • (e + g) = r (i + k) (j + k) := by simp only [r]; module
  have next n i j (k : ℕ) : a n i j + k • value n (e + g) = a n (i + k) (j + k) := by rw [add_assoc, ← map_nsmul (value n), ← map_add (value n), step]
  have under {i j} (x : i ≤ B + (d + 1) * q + 2 * C) (y : j ≤ B + (d + 1) * q + 2 * C) : twoFactorBound (r i j) ≤ D := le.trans' <| by
    simp only [r, map_add, map_nsmul, smul_add]; gcongr; exacts [le_rfl, e.2.1, g.2.1]
  have spot i j : s + point (r i j) = s + b + point (i • e + j • g) := (add_assoc ..).symm
  replace wide : IsWide (tiny (e + g)) := fun n => add_comm g e ▸ (wide n).add (convex_term n (tiny e))
  filter_upwards [(Set.finite_Iic (B + (d + 1) * q, B + (d + 1) * q)).eventually_all.2 fun k ⟨(x : k.1 ≤ _ + _), (y : k.2 ≤ _ + _)⟩ => middle (b := r k.1 k.2) pos wide low
      (step .. ▸ under (by omega) (by omega)) fun j l => by rw [step, spot]; exact h _ (by omega) _ (by omega),
    (Set.finite_Iic (L + Summit.Generic.reach d, A + L + Summit.Generic.reach d)).eventually_all.2 fun k ⟨(x : k.1 ≤ _ + _), (y : k.2 ≤ _ + _)⟩ =>
      letI ν := κ + (N + (d * A + o + C)) • tiny (e + g)
      (h (d * A + o + k.1 + C) (by omega) (d * A + o + k.2 + C) (by omega)).1.loses (near_tiny (tiny (c + (k.1 • e + k.2 • g))).2.1 _) ν.2.1 ν.2.2]
    with n round loses V J Q π x reg onto co div
  have p := mul_pos pos V.pos
  have one : (1 : ℝ) ≤ (d + 2) ^ ((d + 1) * q) := one_le_pow₀ (by linarith [d.cast_nonneg (α := ℝ)])
  have am : IsAmple ((W.Y n).all.rich H) (value n (e + g)) := by rw [value_eq, add_right_comm, add_comm]; exact (wide n).add ((e + g).2.2 n)
  have cva i j : Cvx (a n i j).1 := (convex_flat ..).add (convex_value ..)
  replace round i j (x : i ≤ _) (y : j ≤ _) : IsRound J.inner (value n (e + g)) (a n (i + C) (j + C)) ((C + 2 * (d + 2)) * (δ * V.w)) :=
    IsRound.mono (by simpa only [step] using round (i, j) ⟨x, y⟩ V J) (by gcongr; simp; positivity)
  have tight {i j} (x : i ≤ B) (y : j ≤ B) := J.tight (t := q) am (cva (i + C) (j + C)) (δ := (C + 2 * (d + 2)) * (δ * V.w)) (by positivity)
    (fun k l => by rw [next, add_right_comm i, add_right_comm j]; exact round _ _ (by dsimp; omega) (by dsimp; omega)) rfl
  simp only [← mul_assoc _ _ (δ * V.w)] at tight
  let v := term n (κ + (N + (d * A + o + C)) • tiny (e + g)) + (d * A + o + C) • twoFactorBound (e + g)
  have base : value n ⟨(b, tiny c, twoFactorBound c), c.2.1, cv⟩ = degree F n b + term n (tiny c) + twoFactorBound c := rfl
  have here (i j : ℕ) : value n (i • e + j • g) + value n c + degree F n t =
      degree F n (s + b + point ((d * A + o + i + C) • e + (d * A + o + j + C) • g)) + term n (tiny (c + (i • e + j • g))) + twoFactorBound (c + (i • e + j • g)) := by
    have := congr(degree F n $eq); simp only [map_add, map_nsmul, value_eq] at this ⊢; linear_combination (norm := module) this
  have there (i j : ℕ) : value n (i • e + j • g) + value n c + degree F n t + v = a n (d * A + o + i + C) (d * A + o + j + C) := by
    rw [here]; simp only [a, r, v, map_add, map_nsmul, base]; simp only [value_eq]; module
  have ray (k : ℕ) : k • value n (e + g) + (value n c - o • value n (e + g) + degree F n t + v) = a n (d * A + k + C) (d * A + k + C) := by
    have := there k k; simp only [a, r, map_add, map_nsmul] at this ⊢; linear_combination (norm := module) this
  replace loses i j (x : i ≤ L + Summit.Generic.reach d) (y : j ≤ A + L + Summit.Generic.reach d) :
      letI b := value n (i • e + j • g) + value n c + degree F n t; Lift.Loses J.inner b (b + v) (3 * (δ * V.w)) := by
    have sum : value n (i • e + j • g) + value n c + degree F n t + v = _ := (congrArg (· + v) (here ..)).trans (add_add_add_comm ..)
    rw [sum, here]
    refine loses (i, j) ⟨x, y⟩ V J ((F.convex_deg _ n).add (convex_term n (tiny (c + (i • e + j • g))))) (convex_of (((convex_value ..).add (convex_value ..)).add (F.convex_deg t n)) (here ..).symm)
      (convex_of (cva _ _) (sum.symm.trans (there ..))) (c + _).2.1 (le_add_of_nonneg_right (nsmul_nonneg (e + g).2.1 _))
      (le_of_eq_of_le ?_ (under (i := d * A + o + i + C) (j := d * A + o + j + C) (by omega) (by omega)))
    change twoFactorBound _ + _ = twoFactorBound (c + _); simp only [map_add, map_nsmul]; module
  have lift (l i j : ℕ) : l • value n g + (value n (i • e + j • g) + value n c) = value n (i • e + (j + l) • g) + value n c := by simp only [map_add, map_nsmul]; module
  have room {z : ℝ} (l : z ≤ 2 * (C + 2 * (d + 2))) : z * (δ * V.w) ≤ (d + 2) ^ ((d + 1) * q) * (2 * (C + 2 * (d + 2))) * (δ * V.w) := by grw [← one, one_mul, l]
  let Γ := Iic (L ⊔ Summit.Generic.reach d, L ⊔ Summit.Generic.reach d)
  have mem {k} (m : k ∈ Γ) : k.1 ≤ L ⊔ Summit.Generic.reach d ∧ k.2 ≤ L ⊔ Summit.Generic.reach d := mem_Iic.1 m
  refine ⟨v, Γ.image fun k => value n (k.1 • e + k.2 • g), ⟨am, by simpa using convex_value n e, by have := ray 0 ▸ cva _ _; rwa [zero_nsmul, zero_add] at this, fun k m => ?_,
    fun k l => mem_image.2 ⟨(k, k), by simp [Γ, l], by simp⟩, forall_mem_image.2 fun k m => .of_nef (convex_value ..) ?_, forall_mem_image.2 fun k m l z => ?_,
    forall_mem_image.2 fun k m i => ?_, forall_mem_image.2 fun k _ => (convex_value ..).add (convex_value ..),
    show 0 ≤ v from add_nonneg ((κ + _).2.2 n).2 (nsmul_nonneg (e + g).2.1 _)⟩, 
    fun k l => ⟨mem_image.2 ⟨(k, 0), by simp [Γ, l], by simp⟩, mem_image.2 ⟨(0, k), by simp [Γ, l], by simp⟩, fun j o => mem_image.2 ⟨(k, j), by simp [Γ, l, o], by simp⟩⟩⟩
  · rw [mem_Icc] at m; rw [ray]
    exact ⟨(round _ _ (by dsimp; omega) (by dsimp; omega)).mono (room (le_mul_of_one_le_left (by positivity) one_le_two)), tight (by omega) (by omega)⟩
  · have := mem m
    change Cvx (K • value n (e + g) - value n (k.1 • e + k.2 • g)).1
    refine convex_of (convex_value n ((K - k.1) • e + (K - k.2) • g)) ?_
    simp only [map_add, map_nsmul]; rw [sub_nsmul _ (by omega), sub_nsmul _ (by omega)]; module
  · have := mem m; have : l ≤ A := by simp only [mem_insert, mem_singleton] at z; have := steps false; have := steps true; omega
    rw [lift]; exact ⟨there .. ▸ tight (by omega) (by omega), le_trans (loses _ _ (by omega) (by omega)) (room (by norm_cast; omega))⟩
  have := mem m; have le := steps i
  refine (J.spanned (v := v) (δ := 3 * (δ * V.w)) reg π onto (div i) (convex_nsmul (convex_value n g) _) (((convex_value ..).add (convex_value ..)).add (F.convex_deg t n))
    ⟨add_nonneg ((κ + _).2.2 n).2 (nsmul_nonneg (e + g).2.1 _), there .. ▸ cva ..⟩ ?_ (by abel) ?_).trans (mul_assoc _ (3 : ℝ) _ ▸ room (by norm_cast; omega))
  · exact convex_add (cva (d * A + o + k.1 + C) (d * (A - Lift.steps d i) + o + k.2 + C)) co (by
      rw [there]; simp only [a, r, map_add, map_nsmul, add_nsmul, mul_nsmul', sub_nsmul _ le]; module)
  simp only [List.forall_mem_cons, lift]; exact ⟨loses _ _ (by omega) (by omega), loses _ _ (by omega) (by omega), nofun⟩

end FormsAsCovers.Summit.Prime.Interior

import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Functor.TermOfCell
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Constants.SparseCountableUltralimit

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Prime.Lift

open CategoryTheory Limits GaussianFoundations GaussianFoundations.Laurent Matrix GenericFibreTheory.Rational
open QuaternionForms (Mx.img Mx.rk Mx.lin Mx.img_le_img)
open GaussianFoundations.TestsBoundedBy (odd spare)
open Grand.Variety (ev od)
open Grand.Limit (Divisors)
open FormsAsCovers.Summit.Diagonal.PartialClassEmbedding (ground ground_mem)
open FormsAsCovers.Summit.Model.Over (oddCopy_mem)

attribute [local instance] Abelian.hasFiniteBiproducts

local notation "Cvx" => Grand.Limit.IsConvex
local infixl:70 " ⬝ " => @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {B : Ground} {P K L ι : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} {z W h : Deg H} [OpField K] [OpField L]
  {split : B.SplitsAt tripleUltrafilter} (k : Fits X z W h) (τ : Probe (X.self.all.axes H) (X.self.all.rich H)) {c : B.Cell tripleUltrafilter} {m : ℕ}

theorem hom_injective (f : K →+* L) : Function.Injective f := (injective_iff_map_eq_zero f).2 fun x e =>
  congrFun₂ (QuaternionForms.Mx.rk_eq_zero.1 ((Weak.Action.rk_map f (.of fun _ _ : Unit => x)).symm.trans ((congrArg _ (Matrix.ext fun _ _ => e)).trans QuaternionForms.Mx.rk_zero))) () ()

open QuaternionForms in
theorem saturated_inter {V : Type} [AddCommGroup V] [Module Kᵐᵒᵖ V] {α : Sort*} {U : α → Submodule Kᵐᵒᵖ V} (h : ∀ i, Saturated (U i)) : Saturated (⨅ i, U i) :=
  fun _ z => le_iInf fun i => h i (le_zero_iff.1 ((Rk.anti_right (iInf_le U i)).trans z.le))

theorem exists_meet {α : Type} [Fintype α] {β : ι → Type} [∀ i, Fintype (β i)] (x : ∀ i, Matrix (β i) α L) (y : ∀ i, Matrix (β i) (β i) L) :
    ∃ Z : Matrix α α L, ∀ {γ : Type} [Fintype γ] (w : Matrix α γ L), Mx.img w ≤ Mx.img Z ↔ ∀ i, Mx.img (x i * w) ≤ Mx.img (y i) := by
  classical
  obtain ⟨Z, e⟩ := QuaternionForms.Mx.exists_eq_img (X := ⨅ i, (Mx.img (y i)).comap (Mx.lin (x i))) <| QuaternionForms.Saturated.fg <|
    saturated_inter fun i => (QuaternionForms.saturated_iff_fg.2 (QuaternionForms.Mx.fg_img _)).comap _
  exact ⟨Z, fun w => by simp only [← e, le_iInf_iff, QuaternionForms.Mx.img_mul, Submodule.map_le_iff_le_comap]⟩

variable (c m) in
def Commutes (R R' : Inner Y H A) (a b : Deg H) (x : ∀ g, Matrix (Fin (R'.n (g + b))) (Fin (R.n (g + a))) (Op (c.Λ m).L)) : Prop := ∀ ⦃g g' : Deg H⦄ ⦃s⦄, Cvx g.1 → Cvx g'.1 →
  s ∈ X.self.all.sec ↑(g' - g) → letI t (_ : ℕ × ℕ × ℕ) := ground Y (X.self.oddCopy s)
    x g' * (R.on c m (g + a) (g' + a) t).map (oddSiteHom B.rowsᶜ) = (R'.on c m (g + b) (g' + b) t).map (oddSiteHom B.rowsᶜ) * x g

theorem joins_odd {a g g' : Deg H} {s} (l : Cvx g.1) (u : Cvx g'.1) (n : s ∈ X.self.all.sec ↑(g' - g)) (p : Cvx a.1) : Joins (g + a) (g' + a) fun _ => ground Y (X.self.oddCopy s) :=
  ⟨l.add p, u.add p, fun _ => ground_mem Y (mem_moved (oddCopy_mem n) a)⟩

variable (c m) in
def IsScalar (R : Inner Y H A) (u : Op (c.Λ m).L) : Prop := ∀ ⦃a b : Deg H⦄ ⦃s⦄, letI t (_ : ℕ × ℕ × ℕ) := ground Y s
  Joins a b t → Lies (.range odd) t → ∀ i j, Commute u (oddSiteHom B.rowsᶜ (R.on c m a b t i j))

theorem IsScalar.keeps {R : Inner Y H A} {u} (e : IsScalar c m R u) {a : Deg H} (p : Cvx a.1) (f : _ →+* L) {Z : Matrix (k.TwoRowIndex R.n a) (k.TwoRowIndex R.n a) L}
    (nat : ∀ x, Commutes c m R R a a x → Mx.img ((k.win x).map f * Z) ≤ Mx.img Z) : Mx.img (f u • Z) ≤ Mx.img Z := by
  refine (congrArg Mx.img ?_).trans_le (nat (fun _ => diagonal fun _ => u) fun _ _ s l v n => Matrix.ext fun i j => by
    simpa using (e (joins_odd l v n p) ((lies_pi.2 fun n => Grand.Lift.lies_range odd (s n) : Lies _ (X.self.oddCopy s)).of fun f e =>
      funext fun _ => (ground_smul ..).symm.trans (congrArg _ e)) i j).eq)
  rw [Fits.win, fromBlocks_diagonal, diagonal_map (map_zero _)]; ext (_ | _) <;> simp

variable (R : ι → Inner Y H A) (Λ : AddSubgroup (Deg H))

set_option maxHeartbeats 800000 in
theorem exists_largest (f : Op (c.Λ m).L →+* L) (N : ∀ i a, Matrix (k.TwoRowIndex (R i).n a) (k.TwoRowIndex (R i).n a) L)
    (nat : ∀ i j, ∀ a ∈ Λ, ∀ b ∈ Λ, Cvx a.1 → Cvx b.1 → ∀ x, Commutes c m (R i) (R j) a b x → Mx.img ((k.win x).map f * N i a) ≤ Mx.img (N j b)) :
    ∃ Z : ∀ i a, Matrix (k.TwoRowIndex (R i).n a) (k.TwoRowIndex (R i).n a) L, (∀ i, ∀ a ∈ Λ, Z i a = N i a) ∧
      (∀ i j ⦃a b : Deg H⦄, Cvx a.1 → Cvx b.1 → ∀ x, Commutes c m (R i) (R j) a b x → Mx.img ((k.win x).map f * Z i a) ≤ Mx.img (Z j b)) ∧
      ∀ (θ : L →+* L) (g : Laurent.Sym), (∀ t ∈ B.rows, g t = t) → (∀ x, θ (f x) = f (spare g • x)) → (∀ i, ∀ a ∈ Λ, Cvx a.1 → Mx.img ((Z i a).map θ) ≤ Mx.img (Z i a)) →
        ∀ i (a : Deg H), Cvx a.1 → Mx.img ((Z i a).map θ) ≤ Mx.img (Z i a) := by
  have each (i a) : ∃ Z : Matrix _ (k.TwoRowIndex (R i).n a) L, (a ∈ Λ → Z = N i a) ∧ ∀ {γ : Type} [Fintype γ] (w : Matrix _ γ L), Cvx a.1 → (Mx.img w ≤ Mx.img Z ↔
      ∀ j, ∀ b ∈ Λ, Cvx b.1 → ∀ x, Commutes c m (R i) (R j) a b x → Mx.img ((k.win x).map f * w) ≤ Mx.img (N j b)) := by
    by_cases mem : a ∈ Λ
    · refine ⟨_, fun _ => rfl, fun w p => ⟨fun l j b n q x e => .trans ?_ (nat i j a mem b n p q x e), fun l => ?_⟩⟩
      · rw [QuaternionForms.Mx.img_mul, QuaternionForms.Mx.img_mul]; exact Submodule.map_mono l
      simpa [Fits.win] using l i a mem p (fun _ => 1) fun _ _ _ _ _ _ => (Matrix.one_mul _).trans (Matrix.mul_one _).symm
    obtain ⟨Z, e⟩ := exists_meet (ι := Σ j b, {x // b ∈ Λ ∧ Cvx b.1 ∧ Commutes c m (R i) (R j) a b x}) (fun p => (k.win p.2.2.1).map f) fun p => N p.1 p.2.1
    exact ⟨Z, (mem · |>.elim), fun w _ => (e w).trans ⟨fun l j b n q x e => l ⟨j, b, x, n, q, e⟩, fun l ⟨j, b, x, n, q, e⟩ => l j b n q x e⟩⟩
  choose Z eq spec using each
  refine ⟨Z, eq, fun i j a b p q x e => (spec j b _ q).2 fun l t n r y u => ?_, fun θ g fix turn keep i a p => (spec i a _ p).2 fun j b n q x e => ?_⟩
  · rw [← Matrix.mul_assoc, ← Matrix.map_mul, show k.win y * k.win x = k.win fun g => y g * x g by simp [Fits.win, fromBlocks_multiply]]
    exact (spec i a _ p).1 le_rfl l t n r _ fun _ _ _ p q n => by rw [Matrix.mul_assoc, e p q n, ← Matrix.mul_assoc, u p q n, Matrix.mul_assoc]
  let σ := MulSemiringAction.toRingHom _ (Op (c.Λ m).L) (spare g⁻¹)
  have still {α β : Type} (x : Matrix α β (Op (c.Λ m).L)) : (x.map (oddSiteHom B.rowsᶜ)).map σ = x.map (oddSiteHom B.rowsᶜ) := Matrix.ext fun i j =>
    uses_of_lies (lies_oddRelocation_sdiff (R := B.rowsᶜ) (exists_uses (x i j)).choose_spec.2) g⁻¹ fun t n => Equiv.Perm.inv_eq_iff_eq.2 (fix t (not_not.1 n.2)).symm
  have key := img_map_le θ ((spec i a _ p).1 le_rfl j b n q (fun g => (x g).map σ) fun _ _ _ p q n => by simpa only [Matrix.map_mul, still] using congrArg (Matrix.map · σ) (e p q n))
  rw [Matrix.map_mul, ← Fits.window_map₄, show (((k.win x).map σ).map f).map θ = (k.win x).map f from Matrix.ext fun _ _ => (turn _).trans (congrArg f (by simp [σ]))] at key
  exact key.trans (eq j b n ▸ keep j b n q)

set_option maxHeartbeats 800000 in
theorem exists_terms [Algebra ℚ (Op (c.Λ m).L)] {S : Type} [Ring S] [Algebra ℚ S] [RamanujanBound.BigLength S] {V : Grand.Lift.Carrier _ S} {T : Op (c.Λ m).L →+* L} (N : Kernels (τ.measure.via V) T)
    (o : ∀ i, Opens z (groundCone (R i) split c m)) (f : Op (c.Λ m).L →+* L) (ψ : Op (c.Λ m).L →+* Op (c.Λ m).L) (three : k.three ⊆ Λ) (secs : Set X.self.Ring) {σ : Set _}
    (sparse : ∀ (i j : ι × Λ) (x : Matrix (k.TwoRowIndex (R j.1).n j.2) (k.TwoRowIndex (R i.1).n i.2) (Op (c.Λ m).L)),
      (∀ s ∈ σ, x * ((k.symbols (o i.1) i.2 s).map (R i.1).hide).map od = ((k.symbols (o j.1) j.2 s).map (R j.1).hide).map od * x) →
      Mx.img (x.map f * N.row k (o i.1) i.2) ≤ Mx.img (N.row k (o j.1) j.2))
    (same : ∀ i, ∀ a ∈ Λ, ∀ b ∈ Λ, ∀ s ∈ X.self.oddCopy '' (⋃ y ∈ σ, k.letters y) ∪ (fun s l => ev (s l)) '' secs, Joins a b (fun _ => ground Y s) →
      (((R i).on c m a b fun _ => ground Y s).map (R i).hide).map od = (((R i).on c m a b fun _ => ground Y s).map (oddSiteHom B.rowsᶜ)).map ψ)
    (fixed : ∀ i, ∀ a ∈ Λ, ∀ b ∈ Λ, ∀ s ∈ secs, ∀ r t, letI x := od ((R i).hide ((R i).on c m a b (fun _ => ground Y fun l => ev (s l)) r t)); T x = f x) :
    ∃ t : ∀ i, Term (R i) split k c m ((f.comp ψ).comp (oddSiteHom ∅)) (τ.size V), (∀ i, (t i).rows = Λ ∧ (t i).secs = secs) ∧ (∀ i, ∀ a ∈ Λ, (t i).Z a = N.row k (o i) a) ∧
      (∀ i j ⦃a b : Deg H⦄ ⦃x⦄, Cvx a.1 → Cvx b.1 → IsShift (R i) (R j) a b x →
        Mx.img ((k.win fun g => c.mat m (x g)).map ((f.comp ψ).comp (oddSiteHom ∅)) * (t i).Z a) ≤ Mx.img ((t j).Z b)) ∧
      (∀ i u, (∀ a ∈ Λ, ∀ b ∈ Λ, ∀ s ∈ X.self.oddCopy '' (⋃ y ∈ σ, k.letters y) ∪ (fun s l => ev (s l)) '' secs, Joins a b (fun _ => ground Y s) →
        ∀ r t, Commute u (oddSiteHom B.rowsᶜ ((R i).on c m a b (fun _ => ground Y s) r t))) → ∀ a ∈ Λ, Cvx a.1 → Mx.img (f (ψ u) • (t i).Z a) ≤ Mx.img ((t i).Z a)) ∧
      (∀ i u, IsScalar c m (R i) u → ∀ a : Deg H, Cvx a.1 → Mx.img (f (ψ u) • (t i).Z a) ≤ Mx.img ((t i).Z a)) ∧
      ∀ (θ : L →+* L) (g : Laurent.Sym), (∀ t ∈ B.rows, g t = t) → (∀ x, θ (f (ψ x)) = f (ψ (spare g • x))) → (∀ i, ∀ a ∈ Λ, Cvx a.1 → Mx.img (((t i).Z a).map θ) ≤ Mx.img ((t i).Z a)) →
        ∀ i (a : Deg H), Cvx a.1 → Mx.img (((t i).Z a).map θ) ≤ Mx.img ((t i).Z a) := by
  classical
  have core (i j) (a : Deg H) (u : a ∈ Λ) (b : Deg H) (v : b ∈ Λ) (p : Cvx a.1) (q : Cvx b.1) (x : ∀ g, Matrix (Fin ((R j).n (g + b))) (Fin ((R i).n (g + a))) (Op (c.Λ m).L))
      (e : ∀ g ∈ Λ, ∀ g' ∈ Λ, ∀ s ∈ ⋃ y ∈ σ, k.letters y, Cvx g.1 → Cvx g'.1 → s ∈ X.self.all.sec ↑(g' - g) → letI t (_ : ℕ × ℕ × ℕ) := ground Y (X.self.oddCopy s)
        x g' * ((R i).on c m (g + a) (g' + a) t).map (oddSiteHom B.rowsᶜ) = ((R j).on c m (g + b) (g' + b) t).map (oddSiteHom B.rowsᶜ) * x g) :
      Mx.img ((k.win x).map (f.comp ψ) * N.row k (o i) a) ≤ Mx.img (N.row k (o j) b) := sparse (i, ⟨a, u⟩) (j, ⟨b, v⟩) ((k.win x).map ψ) fun y mem =>
    k.window_map₄ x ψ ▸ k.win_mul_symbols_comm_of_oddCopy (o i) (o j) p q (od.comp (R i).hide) (od.comp (R j).hide) _ y fun g g' s s₁ s₂ letter l r n => by
      have key (i a u p) := same i _ (add_mem (three s₁) u) (g' + a) (add_mem (three s₂) u) _ (.inl ⟨s, Set.mem_biUnion mem letter, rfl⟩) (joins_odd l r n p)
      have := congrArg (Matrix.map · ψ) (e g (three s₁) g' (three s₂) s (Set.mem_biUnion mem letter) l r n)
      simp only [Matrix.map_mul, ← key i a u p, ← key j b v q] at this; exact this
  obtain ⟨U, row, nat, turns⟩ := exists_largest k R Λ (f.comp ψ) (fun i => N.row k (o i)) fun i j a u b v p q x e => core i j a u b v p q x fun _ _ _ _ _ _ l r n => e l r n
  have shift (i j) ⦃a b : Deg H⦄ ⦃x⦄ (p : Cvx a.1) (q : Cvx b.1) (l : IsShift (R i) (R j) a b x) :
      Mx.img ((k.win fun g => c.mat m (x g)).map ((f.comp ψ).comp (oddSiteHom ∅)) * U i a) ≤ Mx.img (U j b) := by
    have := nat i j p q (fun g => (c.mat m (x g)).map (oddSiteHom ∅)) fun _ _ _ u v n => l.comm c m (joins_odd u v n p) (joins_odd u v n q)
    rwa [← Fits.window_map₄] at this
  have scalars (i u) (e : IsScalar c m (R i) u) (a : Deg H) (p : Cvx a.1) : Mx.img (f (ψ u) • U i a) ≤ Mx.img (U i a) := e.keeps k p (f.comp ψ) (nat i i p p)
  refine ⟨fun e => ⟨U e, fun p q => shift e e p q, Λ, secs, fun _ _ _ _ _ α β _ _ _ a b s l p q n among => ?_⟩, fun _ => ⟨rfl, rfl⟩, row, shift, fun i u e a mem p => ?_, scalars, turns⟩; swap
  · dsimp only; rw [row i a mem]
    refine (congrArg Mx.img ?_).trans_le (core i i a mem a mem p p (fun _ => diagonal fun _ => u) fun _ x _ y s t l r n => Matrix.ext fun i j => by
      simpa using (e _ (add_mem x mem) _ (add_mem y mem) _ (.inl ⟨s, t, rfl⟩) (joins_odd l r n p) i j).eq)
    rw [Fits.win, fromBlocks_diagonal, diagonal_map (map_zero _)]; ext (_ | _) <;> simp
  have mem (i j) := even_mem (n i j)
  have main := k.rank_even_sections (o e) (R e).hide (τ.isSylvester V) l (τ := T) ⟨N.Z, N.natural, by simpa only [← τ.via_eq] using @N.rank⟩ p q n
  rw [show (fun j => N.Z fun s => (k.symbols (o e) (b j) s).map (R e).hide) = (U e <| b ·) from funext fun j => (row e _ (among.2.1 j)).symm] at main
  refine .trans ?_ main
  have scalar := scalars e; specialize same e; specialize fixed e
  clear main core sparse shift turns nat row scalars
  generalize U e = Z at scalar ⊢
  have joins (i j) {g : Deg H} (l : Grand.Limit.IsConvex g.1) {s} (n : s ∈ X.self.all.sec ↑(b j - a i)) : Joins (g + a i) (g + b j) fun _ => ground Y s :=
    ⟨l.add (p i), l.add (q j), fun _ => by rw [add_sub_add_left_eq_sub]; exact ground_mem Y n⟩
  obtain ⟨_, ⟨v, rfl⟩, comm, swap⟩ := exists_even (R e) c m fun x : α × β × Bool =>
    joins x.1 x.2.1 (g := bif x.2.2 then high k.support else low k.support) (x.2.2.rec k.rows.1 k.rows.2.1) (n ..)
  let w := v.map (f.comp ψ).toMonoidHom
  have keep : Mx.img ((blockDiagonal' (Z <| b ·)).map (turn w)) = Mx.img (blockDiagonal' (Z <| b ·)) := by
    have eq (x : Matrix (Σ j, k.TwoRowIndex (R e).n (b j)) (Σ j, k.TwoRowIndex (R e).n (b j)) L) : x.map (turn w) = w⁻¹.1 • x * Matrix.diagonal fun _ => w.1 := Matrix.ext fun _ _ => by rw [mul_diagonal]; rfl
    refine (Grand.Lift.eq_of_rank (QuaternionForms.Mx.fg_img _) (QuaternionForms.Mx.fg_img _) ?_ (Weak.Action.rk_map ..).ge)
    rw [eq]; exact (QuaternionForms.Mx.img_mul_le ..).trans (scalar_dvd fun j => scalar v⁻¹.1 (fun _ _ _ p l i j => (comm p l i j).units_inv_left) _ (q j))
  refine .trans (rk_cols (congrArg Mx.img ?_) keep.symm) ((congrArg Mx.rk (fromCols_map ..).symm).trans (Weak.Action.rk_map (turn w) _))
  have entry {x x' t} (e : v.1 * x = x' * v.1) (k : t = ψ x') (l : T t = f t) : f (ψ x) = turn w (T t) :=
    l ▸ (turn_eq.2 (k ▸ (((f.comp ψ).map_mul ..).symm.trans (congrArg _ e.symm)).trans ((f.comp ψ).map_mul ..))).symm
  have both {g} (u : g ∈ k.three) (p : Cvx g.1) (i j) := have x := add_mem (three u) (among.1 i); have y := add_mem (three u) (among.2.1 j)
    And.intro (same _ x _ y _ (.inr ⟨_, among.2.2 i j, rfl⟩) (joins i j p (mem i j))) (fixed _ x _ y _ (among.2.2 i j))
  have lo := both (.inr (.inl rfl)) k.rows.1; have hi := both (.inr (.inr rfl)) k.rows.2.1
  ext ⟨j, r | r⟩ ⟨i, t | t⟩
  exacts [entry (swap (i, j, false) r t) (congrFun₂ (lo i j).1 r t) ((lo i j).2 r t), by simp [Fits.win, tiles, -QuaternionForms.moveHom_apply], by simp [Fits.win, tiles, -QuaternionForms.moveHom_apply],
    entry (swap (i, j, .true) r t) (congrFun₂ (hi i j).1 r t) ((hi i j).2 r t)]

end FormsAsCovers.Summit.Prime.Lift

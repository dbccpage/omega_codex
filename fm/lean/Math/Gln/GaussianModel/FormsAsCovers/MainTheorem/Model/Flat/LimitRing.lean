import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Basic
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.ApproximateSections

noncomputable section
namespace FormsAsCovers.Summit.Model
open GaussianFoundations.Laurent Grand Grand.Variety Grand.Limit Filter Topology Finset
open RamanujanBound (Koszul.d Koszul.d_apply Koszul.sign)

local notation "I" => ℕ × ℕ × ℕ

abbrev Tiny := {δ : I → ℝ // (∀ q, 0 < δ q) ∧ Tendsto δ tripleUltrafilter (𝓝 0)}

theorem Tiny.exists {p : I → ℝ → Prop} (one : ∀ q, p q 1) (h : ∀ ε > 0, ∀ᶠ q in tripleUltrafilter, p q ε) : ∃ δ : Tiny, ∀ q, p q (δ.1 q) := by
  classical
  refine ⟨⟨fun q => 1 / ((q.1.findGreatest fun j => p q (1 / (j + 1)) : ℕ) + 1), fun _ => by positivity, tendsto_one_div_add_atTop_nhds_zero_nat.comp ?_⟩,
    fun q => Nat.findGreatest_spec (P := fun j => p q (1 / (j + 1))) (Nat.zero_le _) (by simpa using one q)⟩
  exact tendsto_atTop.2 fun j => ((tendsto_stage.mono_right Nat.hyperfilter_le_atTop).eventually_ge_atTop j).mp
    ((h (1 / (j + 1)) (by positivity)).mono fun _ k l => Nat.le_findGreatest l k)

instance : Nonempty Tiny := (Tiny.exists (p := fun _ _ => True) (by simp) (by simp)).nonempty

def Tiny.add (a b : Tiny) : Tiny := ⟨a.1 + b.1, fun q => add_pos (a.2.1 q) (b.2.1 q), by simpa using! a.2.2.add b.2.2⟩

instance : IsDirectedOrder Tiny := ⟨fun a b => ⟨a.add b, fun q => le_add_of_nonneg_right (b.2.1 q).le, fun q => le_add_of_nonneg_left (a.2.1 q).le⟩⟩

section
variable {A B ι : Type} [Ring A] [Ring B] {d : ℕ} (x : Fin d → Subring.center A)

theorem koszul_mul (c : Finset (Fin d) → A) (t T) : Koszul.d x (c · * t) T = Koszul.d x c T * t :=
  (Tests.map_koszul (.mulRight t) (x := x) (fun _ _ => mul_assoc ..) c T).symm

theorem koszul_seq (f : (ι → A) →+* B) (y : Fin d → Subring.center B) (h : ∀ i, (y i).1 = f fun _ => x i) (b : Finset (Fin d) → ι → A) (T) :
    f (fun q => Koszul.d x (b · q) T) = Koszul.d y (f <| b ·) T :=
  (congrArg _ (funext fun q => (Tests.map_koszul (Pi.evalAddMonoidHom _ q) (x := x) (fun _ _ => rfl) b T).symm)).trans
    (Tests.map_koszul f.toAddMonoidHom (fun i m => (map_mul f (fun _ => (x i).1) m).trans (congrArg (· * _) (h i).symm)) b T)

end

namespace Over
variable {P ι : Type} [Divisors P] {d : ℕ} {X : Model P d} (Y : X.Over) {D D' U : P → ℝ}

def seq : (I → Y.Ring) →+* Y.flat.Fn := mk₃.comp (Y.fn.compLeft I)

def NearSection₂ (U D : P → ℝ) (b : I → Y.Ring) : Prop := ∀ᶠ δ : Tiny in atTop, ∀ q, b q ∈ Y.all.sec (D + δ.1 q • U)

structure IsDen (U : P → ℝ) (τ : I → Y.Ring) : Prop where
  fat : Y.NearSection₂ U 0 τ
  unit : IsUnit (Y.seq τ)

def IsWide (D : P → ℝ) (s : Y.flat.Fn) : Prop := ∃ a, mk₃ a = s ∧ Tendsto a tripleUltrafilter (Y.nearby D)

variable {Y} {b b' τ τ' : I → Y.Ring} {s t : Y.flat.Fn}

theorem isUnit_seq {δ : Tiny} (h : ∀ q, 1 - δ.1 q ≤ ‖Y.fn (τ q)‖) : IsUnit (Y.seq τ) := isUnit_iff_rank.2 <| (GaussianFoundations.Laurent.rank_le_one _).antisymm <|
  le_of_tendsto_of_tendsto' (by simpa using δ.2.2.const_sub 1) (tendsto_mk₃ _) h

theorem NearSection₂.of (big : X.IsBig U) (δ : Tiny) (h : ∀ q, b q ∈ Y.all.sec (D + δ.1 q • U)) : Y.NearSection₂ U D b :=
  (eventually_ge_atTop δ).mono fun _ l q => Y.sec_le (add_le_add le_rfl (smul_le_smul_of_nonneg_right (l q) big.nonneg)) (h q)

theorem NearSection₂.of_mem (big : X.IsBig U) (h : ∀ q, b q ∈ Y.all.sec D) : Y.NearSection₂ U D b :=
  .of_forall fun δ q => Y.sec_le (le_add_of_nonneg_right (big.smul (δ.2.1 q)).nonneg) (h q)

theorem NearSection₂.le (h : Y.NearSection₂ U D b) (l : D ≤ D') : Y.NearSection₂ U D' b := Eventually.mono h fun _ h q => Y.sec_le (add_le_add l le_rfl) (h q)

theorem NearSection₂.add (h : Y.NearSection₂ U D b) (k : Y.NearSection₂ U D b') : Y.NearSection₂ U D (b + b') := (Eventually.and h k).mono fun _ h q => add_mem (h.1 q) (h.2 q)

theorem NearSection₂.sub (h : Y.NearSection₂ U D b) (k : Y.NearSection₂ U D b') : Y.NearSection₂ U D (b - b') := (Eventually.and h k).mono fun _ h q => sub_mem (h.1 q) (h.2 q)

variable (big : X.IsBig U)

include big in
theorem NearSection₂.mul (h : Y.NearSection₂ U D b) (k : Y.NearSection₂ U D' b') : Y.NearSection₂ U (D + D') (b * b') := let ⟨δ, h⟩ := (Eventually.and h k).exists
  .of big (δ.add δ) fun q => Y.sec_le (le_of_eq (by dsimp [Tiny.add]; module)) (Y.all.mul (h.1 q) (h.2 q))

include big in
theorem NearSection₂.den (h : Y.NearSection₂ U D b) (k : Y.IsDen U τ) : Y.NearSection₂ U D (b * τ) := (h.mul big k.1).le (add_zero D).le

include big in
theorem IsDen.mul (h : Y.IsDen U τ) (k : Y.IsDen U τ') : Y.IsDen U (τ * τ') := ⟨h.1.den big k, by rw [map_mul]; exact h.2.mul k.2⟩

include big in
theorem IsDen.one : Y.IsDen U 1 := ⟨.of_mem big fun _ => Y.all.one le_rfl, by simp⟩

include big in
theorem exists_den_all [Finite ι] {p : ι → (I → Y.Ring) → Prop} (mono : ∀ i {τ ρ}, p i τ → Y.IsDen U ρ → p i (τ * ρ))
    (h : ∀ i {τ}, Y.IsDen U τ → ∃ ρ, Y.IsDen U ρ ∧ p i (τ * ρ)) : ∃ τ, Y.IsDen U τ ∧ ∀ i, p i τ := by
  cases nonempty_fintype ι
  suffices ∀ s : Finset ι, ∃ τ, Y.IsDen U τ ∧ ∀ i ∈ s, p i τ by simpa using this univ
  refine fun s => s.cons_induction ⟨1, .one big, by simp⟩ fun i s _ ⟨τ, a, b⟩ => ?_
  obtain ⟨ρ, c, e⟩ := h i a
  exact ⟨_, a.mul big c, (forall_mem_cons ..).2 ⟨e, fun j m => mono j (b j m) c⟩⟩

include big in
theorem NearSection₂.isWide (h : Y.NearSection₂ U D b) (c : IsConvex D) : Y.IsWide D (Y.seq b) := by
  obtain ⟨⟨δ, h⟩, M, p, l⟩ := And.intro (Eventually.exists h) (X.exists_le_weak big.convex)
  refine ⟨_, rfl, nearby_of_weak c fun ε z => (δ.2.2.eventually_le_const (div_pos z p)).mono fun q k =>
    ⟨_, Divisors.add_mem c (big.smul (δ.2.1 q)).convex, fun x => add_le_add le_rfl ?_, h q⟩⟩
  have := δ.2.1 q; have := X.weak_pos x
  grw [Pi.smul_apply, smul_eq_mul, le_of_abs_le (l x), ← mul_assoc, (le_div_iff₀ p).1 k]

include big in
theorem IsWide.exists_fraction (h : Y.IsWide D s) (c : IsConvex D) {E : I → P → ℝ} (e : ∀ q, IsConvex (E q))
    (lim : ∀ ε > 0, ∀ᶠ q in tripleUltrafilter, ∀ p, |E q p - D p| ≤ ε * X.weak p) :
    ∃ τ b, ∃ δ : Tiny, Y.IsDen U τ ∧ (∀ q, b q ∈ Y.all.sec (E q + δ.1 q • U)) ∧ s * Y.seq τ = Y.seq b := by
  obtain ⟨a, rfl, t⟩ := h
  obtain ⟨δ, k⟩ := Tiny.exists (p := fun q ε => ∃ τ ∈ Y.all.sec (ε • U), ∃ b ∈ Y.all.sec (E q + ε • U), 1 - ε ≤ ‖Y.fn τ‖ ∧ ‖a q * Y.fn τ - Y.fn b‖ ≤ ε)
    (fun _ => ⟨0, zero_mem _, 0, zero_mem _, by simp⟩) fun ε p => let ⟨η, z, k⟩ := eventually_fraction' (Y := Y) c (big.smul p).convex (big.smul p).pos p
      ((t.eventually k).and (lim η z)).mono fun q h => h.1 _ (e q) h.2
  choose τ m b n u l using k
  exact ⟨τ, b, δ, ⟨.of big δ (by simpa only [zero_add] using m), isUnit_seq u⟩, n,
    (map_mul mk₃ ..).symm.trans (mk₃_eq_iff.2 (squeeze_zero (fun _ => norm_nonneg _) l δ.2.2))⟩

include big in
theorem NearSection₂.exists_eq (h : Y.NearSection₂ U D b) (k : Y.NearSection₂ U D b') (c : IsConvex D) (e : Y.seq b = Y.seq b') : ∃ τ, Y.IsDen U τ ∧ b * τ = b' * τ := by
  obtain ⟨γ, m⟩ := Eventually.exists (h.sub k)
  obtain ⟨δ, k⟩ := Tiny.exists (p := fun q ε => ∃ τ ∈ Y.all.sec (ε • U), 1 - ε ≤ ‖Y.fn τ‖ ∧ (b - b') q * τ = 0) (fun _ => ⟨0, zero_mem _, by simp⟩) fun ε p => by
    obtain ⟨η, z, k⟩ := exists_annihilator (Y := Y) (D := D + U) (Divisors.add_mem c big.convex) (big.smul p).convex (big.smul p).pos p
    filter_upwards [(mk₃_eq_iff.1 e).eventually_le_const z, γ.2.2.eventually_le_const one_pos] with q l o
    exact k _ (Y.sec_le (add_le_add le_rfl (smul_le_of_le_one_left big.nonneg o)) (m q)) ((congrArg _ (map_sub ..)).trans_le l)
  choose τ m u z using k
  exact ⟨τ, ⟨.of big δ (by simpa only [zero_add] using m), isUnit_seq u⟩, sub_eq_zero.1 ((sub_mul ..).symm.trans (funext z))⟩

theorem IsWide.zero : Y.IsWide D 0 := ⟨_, map_zero Y.seq, nearby_sec (s := 0) (.of_forall fun _ => zero_mem _)⟩

theorem IsWide.mono (h : Y.IsWide D s) (l : D ≤ D') : Y.IsWide D' s := h.imp fun _ h => ⟨h.1, h.2.mono_right (nearby_mono l)⟩

theorem IsWide.sub (c : IsConvex D) : Y.IsWide D s → Y.IsWide D t → Y.IsWide D (s - t) := by
  rintro ⟨a, rfl, h⟩ ⟨b, rfl, k⟩; exact ⟨_, map_sub .., nearby_sub c h k⟩

variable (Y) in
def wideSec (D : P → ℝ) : AddSubgroup Y.flat.Fn := .ofSub {s | s = 0 ∨ ∃ V, IsConvex V ∧ V ≤ D ∧ Y.IsWide V s} ⟨0, .inl rfl⟩ <| by
  simp only [← sub_eq_add_neg]
  rintro s (rfl | ⟨V, c, l, h⟩) t (rfl | ⟨W, e, k, m⟩)
  exacts [.inl (sub_self _), .inr ⟨W, e, k, .sub e .zero m⟩, .inr ⟨V, c, l, .sub c h .zero⟩,
    have v := Divisors.sup_mem c e; .inr ⟨_, v, sup_le l k, .sub v (h.mono le_sup_left) (m.mono le_sup_right)⟩]

theorem mem_wideSec (c : IsConvex D) : s ∈ Y.wideSec D ↔ Y.IsWide D s :=
  ⟨by rintro (rfl | ⟨_, -, l, h⟩); exacts [.zero, h.mono l], fun h => .inr ⟨D, c, le_rfl, h⟩⟩

theorem wideSec_mono : Monotone Y.wideSec := fun _ _ l _ => Or.imp_right fun ⟨V, c, k, h⟩ => ⟨V, c, k.trans l, h⟩

theorem mul_mem_wideSec : s ∈ Y.wideSec D → t ∈ Y.wideSec D' → s * t ∈ Y.wideSec (D + D') := by
  rintro (rfl | ⟨V, c, l, a, rfl, h⟩) n
  · simp
  obtain rfl | ⟨W, e, k, b, rfl, m⟩ := n
  exacts [by simp, .inr ⟨_, Divisors.add_mem c e, add_le_add l k, _, map_mul .., nearby_mul c e h m⟩]

include big

theorem NearSection₂.mem (h : Y.NearSection₂ U D b) (c : IsConvex D) : Y.seq b ∈ Y.wideSec D := (mem_wideSec c).2 (h.isWide big c)

theorem IsDen.mul_mem (h : Y.IsDen U τ) (m : s ∈ Y.wideSec D) : s * Y.seq τ ∈ Y.wideSec D := by
  simpa using mul_mem_wideSec m (h.1.mem big (zero_mem (convex P).Convex))

theorem IsDen.exists_inv (h : Y.IsDen U τ) : ∃ u ∈ Y.wideSec 0, Y.seq τ * u = 1 := by
  have c : IsConvex (0 : P → ℝ) := zero_mem (convex P).Convex
  obtain ⟨⟨a, e, t⟩, b, k⟩ := And.intro (h.1.isWide big c) (mk₃_surjective.exists.1 h.2.exists_right_inv)
  exact ⟨_, (mem_wideSec c).2 ⟨b, rfl, nearby_inv t ((mk₃_eq_iff (a := a * b) (b := 1)).1 (by rwa [map_mul, map_one, e]))⟩, k⟩

theorem exists_den (m : s ∈ Y.wideSec D) : ∃ τ, Y.IsDen U τ ∧ ∃ b, Y.NearSection₂ U D b ∧ s * Y.seq τ = Y.seq b := by
  obtain rfl | ⟨V, c, l, h⟩ := m
  · exact ⟨1, .one big, 0, .of_mem big fun _ => zero_mem _, by simp⟩
  obtain ⟨τ, b, δ, a, m, e⟩ := h.exists_fraction big c (fun _ => c) fun ε z => .of_forall fun _ p => by simpa using (mul_pos z (X.weak_pos p)).le
  exact ⟨τ, a, b, (NearSection₂.of big δ m).le l, e⟩

theorem exists_dens [Finite ι] {s : ι → Y.flat.Fn} {D : ι → P → ℝ} (m : ∀ i, s i ∈ Y.wideSec (D i)) :
    ∃ τ, Y.IsDen U τ ∧ ∀ i, ∃ b, Y.NearSection₂ U (D i) b ∧ s i * Y.seq τ = Y.seq b :=
  exists_den_all big (fun _ _ _ ⟨_, f, e⟩ k => ⟨_, f.den big k, by simp only [map_mul, ← mul_assoc, e]⟩)
    fun i _ k => by simpa only [map_mul, mul_assoc] using exists_den big (k.mul_mem big (m i))

omit big

variable (Y) in
def steady : Y.Ring →+* Y.flat.Fn := Y.seq.comp (Pi.constRingHom ..)

theorem seq_surjective : Function.Surjective Y.seq := mk₃_surjective.comp (UltraPower.mk_surjective late).comp_left

theorem seq_central (h : ∀ q, b q ∈ Subring.center Y.Ring) : Y.seq b ∈ Subring.center _ :=
  Subring.mem_center_iff.2 (seq_surjective.forall.2 fun a => (Commute.map (funext fun q => Subring.mem_center_iff.1 (h q) (a q)) Y.seq).eq)

theorem steady_apply (s) : Y.steady s = Y.seq fun _ => s := rfl

theorem seq_apply (b) : Y.seq b = mk₃ fun q => Y.fn (b q) := rfl

attribute [local irreducible] seq

abbrev steadyCenter (x : Subring.center Y.Ring) : Subring.center Y.flat.Fn := ⟨Y.steady x, seq_central fun _ => x.2⟩

theorem steady_mem {s} : s ∈ Y.all.sec D → Y.steady s ∈ Y.wideSec D := by
  rintro (rfl | ⟨V, Q, q, l, m⟩)
  · simp
  exact wideSec_mono l ((NearSection₂.of_mem X.isBig_first fun _ => (Tests.Tower.mem_sec q).2 m).mem X.isBig_first q.1)

theorem koszul_wide {x} (h : Y.all.IsChart U x) (u : IsConvex U) (v : IsConvex D) {c : Finset (Fin (d + 1)) → Y.flat.Fn} (m : ∀ T, c T ∈ Y.wideSec (D + #T • U))
    (z : Koszul.d (steadyCenter <| x ·) c = 0) : ∃ b : _ → Y.flat.Fn, (∀ T, b T ∈ Y.wideSec (D + #T • U)) ∧ Koszul.d (steadyCenter <| x ·) b = c := by
  have big := X.isBig_first
  have cv (T : Finset (Fin (d + 1))) : IsConvex (D + #T • U) := (convex P).Convex.add_mem v (nsmul_mem u _)
  have lim := koszul_seq x Y.seq (steadyCenter <| x ·) fun _ => steady_apply _
  have right := koszul_mul (steadyCenter <| x ·)
  generalize (steadyCenter <| x ·) = y at lim right z ⊢
  obtain ⟨τ, a, k⟩ := exists_dens big m
  choose b f e using k
  have fat T : Y.NearSection₂ X.first (D + #T • U) fun q => Koszul.d x (b · q) T := (eventually_all.2 f).mono fun δ k q =>
    sum_mem fun i m => zsmul_mem (Y.sec_le (le_of_eq (by rw [← card_erase_add_one m]; module)) (Y.all.mul (mem_of_isChart h i) (k (T.erase i) q))) _
  obtain ⟨ρ, r, z⟩ := exists_den_all big (p := fun T ρ => (fun q => Koszul.d x (b · q) T) * ρ = 0) (fun _ _ _ e _ => by rw [← mul_assoc, e, zero_mul]) fun T ρ r => by
    simpa only [mul_assoc, zero_mul] using ((fat T).den big r).exists_eq big (b' := 0) (.of_mem big fun _ => zero_mem _) (cv T)
      (by simp only [map_mul, lim, ← e, right, z, Pi.zero_apply, zero_mul, map_zero])
  obtain ⟨δ, k⟩ := (eventually_all.2 fun T => (f T).den big r).exists
  choose β n o using fun q => koszul_of_isChart h (D := D + δ.1 q • X.first) (Divisors.add_mem v (big.smul (δ.2.1 q)).convex) (c := fun T => b T q * ρ q)
    (fun T => Y.sec_le (add_right_comm ..).le (k T q))
    (funext fun T => (koszul_mul x (b · q) (ρ q) T).trans (congrFun (z T) q))
  obtain ⟨w, p, inv⟩ := (a.mul big r).exists_inv big
  refine ⟨fun T => Y.seq (β · T) * w, fun T => ?_, funext fun T => ?_⟩
  · simpa only [add_zero] using mul_mem_wideSec ((NearSection₂.of big δ fun q => Y.sec_le (add_right_comm ..).le (n q T)).mem big (cv T)) p
  · rw [right, ← lim fun T q => β q T]
    simp only [o]
    change Y.seq (b T * ρ) * w = _
    rw [map_mul, ← e, mul_assoc (c T), ← map_mul, mul_assoc, inv, mul_one]

variable (Y) in
def wide : Tests.Filtration (convex P) d Y.flat.Fn where
  sec := Y.wideSec
  one l := by simpa using steady_mem (Y.all.one l)
  mul := mul_mem_wideSec
  X := 0
  mem := zero_mem (Y.wideSec 0)
  IsChart U y := ∃ x, Y.all.IsChart U x ∧ y = (steadyCenter <| x ·)
  params u := let ⟨x, h, m, _⟩ := Y.all.params u
    ⟨_, ⟨x, h, rfl⟩, fun i => steady_mem (m i), fun _ v _ _ m _ z => let ⟨b, m, e⟩ := koszul_wide h u v m (z.trans (zero_smul ..))
      ⟨b, 0, m, fun _ => zero_mem _, by rw [e, smul_zero, add_zero]⟩⟩
  skoda {U V s} u v m := by
    have big := X.isBig_first
    obtain ⟨τ, a, b, f, e⟩ := exists_den big m
    obtain ⟨⟨δ, k⟩, w, p, inv⟩ := And.intro (Eventually.exists f) (a.exists_inv big)
    have z q := big.smul (δ.2.1 q)
    choose x hx y hy r _ o using fun q => Y.all.skoda (s := b q) (Divisors.add_mem u (z q).convex) (Divisors.add_mem v (z q).convex)
      (Y.sec_le (by rw [← sup_add, smul_add]; exact add_le_add le_rfl (le_self_nsmul (z q).nonneg d.succ_ne_zero)) (k q))
    have mem {W x} (c : IsConvex W) (h : ∀ q, x q ∈ Y.all.sec (W + δ.1 q • X.first + d • ((U + δ.1 q • X.first) ⊔ (V + δ.1 q • X.first)))) :
        Y.seq x * w ∈ Y.wideSec (W + d • (U ⊔ V)) := by
      have big := big.smul (c := d + 1) (by positivity)
      simpa only [add_zero] using mul_mem_wideSec ((NearSection₂.of (D := W + d • (U ⊔ V)) big δ fun q => Y.sec_le (le_of_eq (by rw [← sup_add]; module)) (h q)).mem big
        ((convex P).Convex.add_mem c (nsmul_mem ((convex P).sup_mem u v) _))) p
    refine ⟨_, mem u hx, _, mem v hy, 0, zero_mem _, ?_⟩
    rw [smul_zero, add_zero, ← add_mul, ← map_add, show x + y = b from funext fun q => by simpa [Tests.Filtration.IsWhole.zero] using o q, ← e, mul_assoc, inv, mul_one]

instance : Y.wide.IsWhole := ⟨rfl⟩

end Over
end FormsAsCovers.Summit.Model

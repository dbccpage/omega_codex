import Gln.GaussianModel.Foundations.LargeExtensions.TiltedSlopes
import Gln.GaussianModel.Foundations.Limit.Slopes
import Gln.GaussianModel.Foundations.Limit.LimitModel
import Gln.GaussianModel.Foundations.Limit.Swaps

noncomputable section
namespace GaussianFoundations.Large
open Lin.Sub Filter Topology Limit
variable {L N : Lin} [World L] [World N] {I ι : Type} [Finite ι] {𝒰 : Ultrafilter I}

theorem eq_of_eventually {u : I → ℝ} {a b} (t : Tendsto u 𝒰 (𝓝 a)) (h : ∀ᶠ i in 𝒰, u i = b) : a = b :=
  tendsto_nhds_unique t (tendsto_nhds_of_eventually_eq h)

theorem divisorDegree_abs_div (φ : Ext L N) (D) : ddeg |φ.div D| = ddeg |D| := by rw [← φ.divisorDegree_div, abs, abs, φ.div_sup, map_neg]

theorem bound_of_ext (φ : Ext L N) {D w a c} {R' R : L.Sub ι} (h : Bound (fun i => φ.div (D i)) w a (φ R') (φ R) c) : Bound D w a R' R c :=
  fun X x => by simpa [φ.deg_eq D x] using h _ (φ.bdl_iff.2 x)

section
variable {K : I → Lin} [∀ i, World (K i)] (Λ : EquivariantLimit 𝒰 K (fun _ => 1) N)

theorem to_lim {X : ∀ i, (K i).Sub ι} {S : Set Site} (c : S.Countable) (o : ∀ᶠ i in 𝒰, On S (X i)) (t : Tame 𝒰 (fun _ => 1) X) :
    Λ.To X (Λ.lim X) := by
  classical
  have e : ∀ᶠ i in 𝒰, (if On S (X i) then X i else ⊥) = X i := o.mono (by simp +contextual)
  obtain ⟨Y, h⟩ := Λ.exists_lim_of_on (X := fun i => if On S (X i) then X i else ⊥) c (fun i => by split <;> simp [*])
    (.of_near fun ε p => ⟨X, t, e.mono fun i e => by simpa [e] using p.le⟩)
  exact (h.congr e).lim_eq ▸ h.congr e

variable [Λ.Diagonal]

theorem bound_lim {D : ι → N.Div} {w a c R' R S' S} (t' : Λ.To R' S') (t : Λ.To R S)
    (h : ∀ᶠ i in 𝒰, Bound (fun j => Λ.term i (D j)) w a (R' i) (R i) c) : Bound D w a S' S c := fun Y b => by
  obtain ⟨X, x⟩ := Λ.exists_best b
  exact le_of_tendsto_of_tendsto ((x.tendsto_deg D).add (x.lim.tendsto_rk.const_mul w))
    ((((x.lim.tendsto_excess₂ t).add (t'.tendsto_excess₂ x.lim)).const_mul a).const_add c) (h.mono fun n h => by simpa using h _ (x.bdl n))

theorem exists_ext_lim {p : I → Prop} (ev : ∀ᶠ i in 𝒰, p i) (χ : ∀ i, p i → Ext L (K i)) (k : ∀ i h, (χ i h).Keeps) :
    ∃ φ : Ext L N, φ.Keeps ∧ (∀ D i h, Λ.term i (φ.div D) = (χ i h).div D) ∧
      ∀ {ι : Type} [Finite ι] {X : L.Sub ι} {Y : ∀ i, (K i).Sub ι}, (∀ i h, χ i h X = Y i) → Λ.To Y (φ X) := by
  classical
  let F {ι : Type} [Finite ι] (X : L.Sub ι) i := if h : p i then χ i h X else ⊥
  have t {ι : Type} [Finite ι] (X : L.Sub ι) : Λ.To (F X) (Λ.lim (F X)) := by
    obtain ⟨S, c, o⟩ := exists_on X
    refine to_lim Λ c (ev.mono fun i h => by simpa [F, h]) fun ε e => ?_
    obtain ⟨Z, b, d⟩ := Degrees.dense.exists_dist_lt X e
    exact ⟨ht Z, ev.mono fun i h => ⟨χ i h Z, (χ i h).bdl_iff.2 b, by simpa [F, h, dist_comm] using d.le, by simp [(χ i h).ht_eq b]⟩⟩
  choose d e using fun D => Λ.exists_div (fun i => if h : p i then (χ i h).div D else 0) (C := ddeg |D|) (ev.mono fun i h => by simp [h, divisorDegree_abs_div])
  let φ : WeakExt L N :=
    { toHom := .mk' (fun X => Λ.lim (F X)) (fun X Y => (((t X).inf (t Y)).congr (ev.mono fun i h => by simp [F, h])).lim_eq)
        (fun f X => (((t X).map f).congr (ev.mono fun i h => by simp [F, h])).lim_eq)
        fun f X => (((t X).comap f).congr (ev.mono fun i h => by simp [F, h])).lim_eq
      rk_eq X := eq_of_eventually (t X).tendsto_rk (ev.mono fun i h => by simp [F, h])
      ht_le b := (t _).ht_le (ev.mono fun i h => by simp [F, h, Ext.bdl_iff, Ext.ht_eq, b])
      div := ⟨⟨d, fun _ _ => Λ.div_ext fun i => by by_cases h : p i <;> simp [e, h]⟩, fun _ _ => Λ.div_ext fun i => by by_cases h : p i <;> simp [e, h]⟩
      div_sup _ _ := Λ.div_ext fun i => by by_cases h : p i <;> simp [e, h, Ext.div_sup]
      divisorDegree_div _ := eq_of_eventually (Λ.tendsto_divisorDegree _) (ev.mono fun i h => by simp [e, h, Ext.divisorDegree_div])
      vol_eq _ X := eq_of_eventually ((t X).tendsto_vol _) (ev.mono fun i h => by simp [F, e, h, Ext.vol_eq])
      map_perm g X := ((Λ.to_perm g (t X)).congr (ev.mono fun i h => by simp [F, h, Ext.map_perm])).lim_eq }
  have keeps : φ.Keeps := fun _ _ _ _ _ _ R' R a b => bound_lim Λ (t R') (t R) (ev.mono fun i h => by simpa [φ, F, e, h] using k i h a b)
  exact ⟨keeps.ext, keeps, fun D i h => (e D i).trans (by simp [h]), fun q => (t _).congr (ev.mono fun i h => by simp [F, h, q])⟩

end

structure Extension (L : Lin) [World L] where
  N : Lin
  [world : World N]
  base : Ext L N
  keeps : base.Keeps
  swaps : (Neutral : Class N).HasSwaps

namespace Extension
attribute [instance] world

abbrev self (s : (Neutral : Class L).HasSwaps) : Extension L := ⟨L, .id L, fun _ _ _ _ _ _ _ _ _ h => h, s⟩

abbrev further (m : Extension L) (φ : Ext m.N N) (k : φ.Keeps) (s : (Neutral : Class N).HasSwaps) : Extension L := ⟨N, φ.comp m.base, k.comp m.keeps, s⟩

instance : Preorder (Extension L) where
  le m m' := ∃ φ : Ext m.N m'.N, φ.Keeps ∧ ∀ (ι : Type) [Finite ι] (X : L.Sub ι), φ (m.base X) = m'.base X
  le_refl m := ⟨_, (self m.swaps).keeps, fun _ _ _ => rfl⟩
  le_trans _ _ _ := fun ⟨φ, k, e⟩ ⟨ψ, k', e'⟩ => ⟨ψ.comp φ, k'.comp k, by simp [e, e']⟩

theorem exists_limit (𝒰 : Ultrafilter I) [u : Unbounded (𝒰 : Filter I)] (m : I → Extension L) :
    ∃ (m' : Extension L) (Λ : EquivariantLimit 𝒰 (fun i => (m i).N) (fun _ => 1) m'.N), Λ.Diagonal ∧ (∀ D i, Λ.term i (m'.base.div D) = (m i).base.div D) ∧
      ∀ (ι : Type) [Finite ι] (X : L.Sub ι), Λ.To (fun i => (m i).base X) (m'.base X) := by
  obtain ⟨N, _, ⟨Λ⟩⟩ := EquivariantLimit.exists_equivariantLimit 𝒰 (fun i => (m i).N) fun _ => one_pos
  have : Λ.Diagonal := ⟨u⟩
  obtain ⟨φ, k, d, t⟩ := exists_ext_lim Λ (eventually_true _) (fun i _ => (m i).base) fun i _ => (m i).keeps
  exact ⟨⟨N, φ, k, Λ.hasSwaps_neutral fun i => (m i).swaps⟩, Λ, this, fun D i => d D i trivial, fun _ _ _ => t fun _ _ => rfl⟩

variable [Nonempty (Extension L)]

theorem exists_upper [LinearOrder I] {m : I → Extension L} (h : Monotone m) : ∃ m', ∀ i, m i ≤ m' := by
  cases isEmpty_or_nonempty I; simp
  have : Unbounded (atTop : Filter (I × ℕ)) := ⟨Prod.snd, by rw [← prod_atTop_atTop_eq]; exact tendsto_snd⟩
  obtain ⟨m', Λ, _, -, t⟩ := exists_limit (.of (atTop : Filter (I × ℕ))) (m ·.1)
  refine ⟨m', fun i => ?_⟩
  choose χ k e using fun (j : I × ℕ) (l : (i, 0) ≤ j) => h l.1
  obtain ⟨φ, k, -, t'⟩ := exists_ext_lim Λ ((eventually_ge_atTop (i, 0)).filter_mono (Ultrafilter.of_le _)) χ k
  exact ⟨φ, k, fun ι _ X => (t' fun j l => e j l ι X).unique (t ι X)⟩

theorem exists_forall (P : I → Extension L → Prop) (up : ∀ i, Monotone (P i)) : ∃ m, ∀ i, (∀ m₁, ∃ m₂ ≥ m₁, P i m₂) → P i m := by
  obtain ⟨_, _⟩ := exists_wellFoundedLT I
  let Q i m := (∀ m₁, ∃ m₂ ≥ m₁, P i m₂) → P i m
  obtain ⟨m, e⟩ : ∃ m : I → Extension L, ∀ i, m i = Classical.epsilon fun x => (∀ j < i, m j ≤ x) ∧ Q i x :=
    ⟨_, WellFoundedLT.fix_eq fun i m => Classical.epsilon fun x => (∀ j h, m j h ≤ x) ∧ Q i x⟩
  have h i : (∀ j < i, m j ≤ m i) ∧ Q i (m i) := WellFoundedLT.induction (motive := fun i => (∀ j < i, m j ≤ m i) ∧ Q i (m i)) i fun i h => by
    obtain ⟨x, l⟩ := exists_upper (m := fun j : Set.Iio i => m j) (monotone_iff_forall_lt.2 fun j k => (h k k.2).1 j)
    obtain ⟨y, l', q⟩ : ∃ y ≥ x, Q i y := by
      by_cases d : ∀ m₁, ∃ m₂ ≥ m₁, P i m₂
      exacts [(d x).imp fun _ h => ⟨h.1, fun _ => h.2⟩, ⟨x, le_rfl, d.elim⟩]
    exact e i ▸ Classical.epsilon_spec (p := fun x => (∀ j < i, m j ≤ x) ∧ Q i x) ⟨y, fun j h => (l ⟨j, h⟩).trans l', q⟩
  obtain ⟨x, l⟩ := exists_upper (monotone_iff_forall_lt.2 fun j i => (h i).1 j)
  exact ⟨x, fun i d => up i (l i) ((h i).2 d)⟩

end Extension
end GaussianFoundations.Large

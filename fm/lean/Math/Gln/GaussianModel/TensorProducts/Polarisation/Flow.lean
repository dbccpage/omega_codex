import Gln.GaussianModel.TensorProducts.Polarisation.Slope
import Gln.GaussianModel.TensorProducts.Polarisation.FixedData
import Gln.GaussianModel.TensorProducts.Base.Fibres

noncomputable section
namespace GaussianTensorProducts.Polar
open Grand.Limit Filter Set MaxClosedConvexSet

section
variable {P : Type} [Divisors P] {e : P ≃ P} {𝒦 𝓛 : MaxClosedConvexSet P} {S G : Set P} {Q δ : ℝ} {u H B : P → ℝ} {F : Set ((P → ℝ) × (P → ℝ))}

variable (e 𝒦 𝓛) in
def Moves : Prop := ∀ H, 𝒦.Mem H ↔ 𝓛.Mem fun p => H (e p)

namespace Moves
variable (h : Moves e 𝒦 𝓛)
include h

omit [Divisors P] in
theorem symm : Moves e.symm 𝓛 𝒦 := fun H => by simp [h _]

omit [Divisors P] in
theorem diff : 𝒦.Diff S Q u → 𝓛.Diff (e ⁻¹' S) Q fun p => u (e p) | ⟨z, _, _, a, b, q⟩ => .of_mem ((h _).1 a) ((h _).1 b) z fun _ => q _

omit [Divisors P] in
theorem maps {Φ} (m : 𝒦.maps.Mem Φ) : 𝓛.maps.Mem fun x => Φ (e x.1, x.2) := ⟨fun H k => by simpa using (h _).1 (m.1 _ ((h.symm H).1 k)), fun p => m.2 (e p)⟩

omit [Divisors P] in
theorem diff' {S u} : 𝒦.maps.Diff S Q u → 𝓛.maps.Diff {x | (e x.1, x.2) ∈ S} Q fun x => u (e x.1, x.2)
  | ⟨z, _, _, a, b, q⟩ => .of_mem (h.maps a) (h.maps b) z fun _ => q _

theorem reach {C} (k : IsMap e.symm) : 𝒦.Reach Q C → 𝓛.Reach Q fun H θ => C (fun p => H (e.symm p)) fun p => θ (e.symm p)
  | ⟨z, _, m, c⟩ => ⟨z, _, h.maps m, fun θ _ m v => c _ _ ((h.symm θ).1 m) (by simpa using k.convex v)⟩

end Moves

variable {f : P → P} (k : IsMap f)

include k in
theorem Beside.pull : Beside H S u → Beside (fun p => H (f p)) (f ⁻¹' S) fun p => u (f p) | ⟨_, d, l, q⟩ => ⟨_, k.dominates d, fun _ => l _, fun _ => q _⟩

variable (f F) in
def moved : Set ((P → ℝ) × (P → ℝ)) := (fun a => (fun p => a.1 (f p), fun p => a.2 (f p))) '' F

theorem errors_pull {y} : y ∈ errors H B G δ F → (∀ p, δ * majorant (f p) ≤ Q * majorant p) →
    k.pull y ∈ errors (fun p => H (f p)) (fun p => B (f p)) (f ⁻¹' G) Q (moved F f)
  | ⟨V, x, h, l, c⟩, b => ⟨fun p => V (f p), k.pull x, ⟨fun _ => h.1 _, k.dominates h.2, Submonoid.closure_le (S := (monomials _ _).comap k.pull) |>.2
      (image_subset_iff.2 fun _ u => by simpa using ((Beside.pull k u).shrink (T := (fun p => V (f p)).support) le_rfl).mem) h.3⟩, fun _ => l _,
    c.imp (fun ⟨c, q⟩ => ⟨fun p m => (c _ m).trans (b p), by simp [q]⟩) fun ⟨a, m, s, c, q⟩ =>
      ⟨_, mem_image_of_mem _ m, s.pull k, fun p m => by linarith [c _ m, b p], by simp [q]⟩⟩

theorem Certified.pull {K ϑ m g δ'} (h : Certified G B K ϑ Q δ F m g) (k : IsMap e) (k' : IsMap e.symm) (b : ∀ p, δ * majorant (e p) ≤ δ' * majorant p) :
    Certified (e ⁻¹' G) (fun p => B (e p)) (fun p => K (e p)) (fun p => ϑ (e p)) Q δ' (moved F e) m
      fun W W' => k.pull (g (fun p => W (e.symm p)) fun p => W' (e.symm p)) := by
  refine ⟨h.1, fun {𝓛} c {S Λ V V' W W' l} host v n w => ?_⟩
  let 𝒦 : MaxClosedConvexSet P := ⟨fun H => 𝓛.Mem fun p => H (e p), fun p => 𝓛.centre (e.symm p), by simpa using 𝓛.mem, 𝓛.mix, 𝓛.sup⟩
  have r : Moves e 𝒦 𝓛 := fun _ => .rfl
  have : 𝒦.Convex := ⟨fun m => by simpa using k'.convex (c.out m)⟩
  let back (W : P × ℝ → ℝ) (x : P × ℝ) := W (e.symm x.1, x.2)
  refine (r.reach k' (h.2 (S := e.symm ⁻¹' S) (V := back V) (V' := back V') (W := back W) (W' := back W') (l := l.map back)
    ⟨fun d => (r.symm.reach k (host.1 (k.dominates d))).mono fun _ _ _ b => by simpa using b.pull k', fun d l => by simpa using r.symm.diff (host.2 (k.dominates d) fun _ => l _)⟩
    ((List.forall_mem_map (f := back) (l := [V, V', W, W'])).2 fun T m => let ⟨v, l⟩ := v T m
      ⟨⟨⟨r.symm.diff' v.diff, fun x => by simpa using v.le (e.symm x.1, x.2), fun _ => v.zero (_, _)⟩, fun _ => v.2 _⟩, fun x => by simpa using l (e.symm x.1, x.2)⟩)
    (by simpa) (List.forall_mem_map.2 fun u m => let ⟨a, _, d, q⟩ := w u m
      ⟨(r.symm.reach k a).mono fun _ _ _ b => by simpa using b.pull k', _, r.symm.diff' d, fun x => by simpa using q (e.symm x.1, x.2)⟩))).mono fun H θ _ s => ?_
  simpa [back, product, map_list_prod, Function.comp_def, List.foldr_map] using s.map k.pull.toLinearMap zero_le_one fun _ m => .single (errors_pull k m b)

end

variable {I P ι J : Type} {n : I → ℕ} [Fintype I] [Setting I n P] {R t Q : ι → ℝ} {u v Ω g : ι → P → ℝ} {S : ι → Set P} {𝒮 : Theory R P}

def carry (t : ℝ) (X : (P → ℝ) → Cls P) (W : P → ℝ) : Cls P := (isMap_flow P t).pull (X fun p => W (flow (-t) p))

@[simp] theorem flow_neg_flow (t : ℝ) (p : P) : flow (-t) (flow t p) = p := by simp [flow_flow, flow_zero]
@[simp] theorem flow_flow_neg (t : ℝ) (p : P) : flow t (flow (-t) p) = p := by simp [flow_flow, flow_zero]

theorem pull_mem_grade {f : P → P} (k : IsMap f) {j x} (m : x ∈ grade P j) : k.pull x ∈ grade P j := by
  suffices (grade P j).map k.pull.toLinearMap ≤ grade P j from this ⟨x, m, rfl⟩
  rw [grade, Submodule.map_pow, Submodule.map_span]
  exact pow_le_pow_left' (Submodule.span_mono (by rintro _ ⟨_, ⟨u, d, rfl⟩, rfl⟩; exact ⟨_, k.divisor d, by simp⟩)) j

theorem Certified.flow {G : Set P} {B K ϑ Q δ F m g δ'} {t : ℝ} (h : Certified G B K ϑ Q δ F m g) (b : ∀ p : P, δ * majorant (flow t p) ≤ δ' * majorant p) :
    Certified (flow t ⁻¹' G) (fun p => B (flow t p)) (fun p => K (flow t p)) (fun p => ϑ (flow t p)) Q δ' (moved F (flow t)) m
      fun W W' => (isMap_flow P t).pull (g (fun p => W (flow (-t) p)) fun p => W' (flow (-t) p)) :=
  h.pull (e := ⟨_, _, flow_neg_flow t, flow_flow_neg t⟩) _ (isMap_flow P _) b

variable (b : Bounded R fun i => Real.exp |t i|)
include b

theorem faint_flow {δ : ι → ℝ} (d : Negligible R δ) : ∀ᶠ ε in faint R, ∀ i (p : P), δ i * majorant (flow (t i) p) ≤ ε i * majorant p :=
  let ⟨_, e, _, l⟩ := ((Pos.size_flow b (Normed.const (R := R) (P := P) .majorant).size).negligible_mul d).exists_pos
  (faint_ge e).mono fun _ h i => ((l i).mono (h i)).le

theorem AtMost.flow (h : AtMost R u v S) : AtMost R (fun i p => u i (flow (t i) p)) (fun i p => v i (flow (t i) p)) fun i => flow (t i) ⁻¹' S i :=
  let ⟨_, d, _, l⟩ := h.out; (faint_flow (P := P) b d).mono fun _ k i p m => by linarith [l i _ m, k i p]

theorem linear_flow : IsLinear R u → IsLinear R fun i p => u i (flow (t i) p)
  | ⟨s, _, _, x, y, m⟩ => ⟨Pos.size_flow b s, _, _, x, y.mul (b.of_nonneg (fun i => (Real.exp_pos (-t i)).le) fun _ => by simp [neg_le_abs]), fun i => by
    simpa only [z_flow, z'_flow, mul_assoc] using (isMap_flow P (t i)).unit (m i)⟩

theorem normed_back (h : Normed R u) : Normed R fun i p => u i (flow (-t i) p) := h.flow (by simpa)

variable {B : J → ι → P → ℝ} {T : J → ι → Set P} {X : J → ι → (P → ℝ) → Cls P}

def Slope.flow (s : Slope 𝒮 Ω g Q B T X) : Slope (𝒮.flow t) (fun i p => Ω i (flow (t i) p)) (fun i p => g i (flow (t i) p)) Q (fun j i p => B j i (flow (t i) p))
    (fun j i => flow (t i) ⁻¹' T j i) fun j i => carry (t i) (X j i) :=
  have k (i) := isMap_flow P (t i)
  { L i p := s.L i (GaussianTensorProducts.flow (t i) p), ψ i p := s.ψ i (GaussianTensorProducts.flow (t i) p), U i p := s.U i (GaussianTensorProducts.flow (t i) p), Q' := s.Q', Λ := s.Λ
    F i := moved (s.F i) (GaussianTensorProducts.flow (t i)), F' i := moved (s.F' i) (GaussianTensorProducts.flow (t i))
    keep j i := GaussianTensorProducts.flow (t i) ⁻¹' s.keep j i, deep j i := GaussianTensorProducts.flow (t i) ⁻¹' s.deep j i, b j i p := s.b j i (GaussianTensorProducts.flow (t i) p)
    bounded := s.bounded, le := s.le, ratio := s.ratio
    unit := ⟨fun i => (k i).unit (s.unit.1 i), Pos.size_flow b s.unit.2⟩
    convex i := (s.convex i).imp (k i).convex (.imp (k i).convex (k i).convex)
    size i _ := s.size i _
    upright := s.upright.imp (.flow b) (.flow b)
    flat := Theory.flat_of_cover (e := Sigma.fst (β := fun i => s.F' i)) (s.flat.flow (b.comp Sigma.fst)).toFull fun i _ ⟨f, m, e⟩ => ⟨⟨i, f, m⟩, rfl, e⟩
    flats i := (s.flats i).imp image_mono (.imp (fun h => forall_mem_image.2 fun f m _ => h f m _) fun h => forall_mem_image.2 fun f m _ => h f m _)
    band j i := (s.band j i).imp (k i).dominates fun h _ => h _
    operator j := let o := s.operator j; ⟨o.normed.flow b, fun _ _ => o.nonneg .., let ⟨_, l, h⟩ := o.linear; ⟨_, linear_flow b l, fun _ _ => h ..⟩,
      fun i _ d => pull_mem_grade _ (o.grade i ((isMap_flow P _).divisor d)),
      fun e _ _ v w => by simpa [carry] using (o.supp e (normed_back (b.comp e) v) (normed_back (b.comp e) w)).flow (b.comp e),
      fun e _ v l => by simpa [carry] using (o.lives e (normed_back (b.comp e) v) fun k p => by simpa using l k (GaussianTensorProducts.flow (-t (e k)) p)).flow (b.comp e)⟩
    machine j := let ⟨_, d, h⟩ := (faint_zero.and (s.machine j)).exists; (faint_flow (P := P) b d.1).mono fun _ l i => let ⟨m, v⟩ := h i
      ⟨⟨by simp [carry, m.1], m.2.flow (l i), m.3.flow (l i), by simpa [carry] using m.4.flow (l i), by simpa [carry] using m.5.flow (l i)⟩, v.flow (l i)⟩
    horocycles j i := (s.horocycles j i).imp (k i).dominates fun h _ => h _
    kills j u l := let ⟨_, a, e, o⟩ := s.kills j (linear_flow (t := (-t ·)) (by simpa) l)
      ⟨_, a.flow b, fun i => by simpa using congrArg (k i).pull (e i), Pos.negligible_flow b o⟩
    vanishes j V W v w l h := by
      simpa [carry, Theory.only] using (s.vanishes j (normed_back b v) (normed_back b w) (fun i p => by simpa using l i (GaussianTensorProducts.flow (-t i) p))
        (by simpa [preimage_preimage, Theory.only] using h.flow (t := (-t ·)) (by simpa))).flow b
    shallow j := (s.shallow j).flow b
    roof j := (s.roof j).flow b
    room j := (s.room j).flow b
    gap j := (s.gap j).mono fun _ h => AtMost.flow b h
    reduces j ε l := by
      obtain ⟨y, w, w', u, u', v, e, small, c, hv, h⟩ := s.reduces j ε l
      obtain ⟨_, d, c⟩ := (faint_zero.and c).exists
      let f (u : ι → P → ℝ) (i p) := u i (GaussianTensorProducts.flow (t i) p)
      exact ⟨f y, f w, f w', f u, f u', f v, fun i => by simpa only [f, Theory.flow, map_add, map_sub, map_smul, IsMap.pull_cl] using congrArg (k i).pull (e i), fun _ _ => small ..,
        (faint_flow (P := P) b d.1).mono fun _ l i => by simpa [carry] using (c i).flow (l i), fun i => (hv i).imp (k i).convex fun h _ => h _,
        (List.forall_mem_map (f := f) (l := [w, w', u, u'])).2 fun u m => (h u m).imp (fun h i => (h i).imp (k i).dominates fun h p => h (GaussianTensorProducts.flow (t i) p)) (AtMost.flow b)⟩ }

end GaussianTensorProducts.Polar

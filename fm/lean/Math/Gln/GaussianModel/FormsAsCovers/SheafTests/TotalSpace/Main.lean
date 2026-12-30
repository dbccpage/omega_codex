import Gln.GaussianModel.FormsAsCovers.SheafTests.TotalSpace.BoundaryVanishing
import Gln.GaussianModel.FormsAsCovers.SheafTests.TotalSpace.ThickSheaf
import Gln.GaussianModel.FormsAsCovers.Period.Local.DisjointFibres
import Gln.GaussianModel.FormsAsCovers.SheafTests.GlobalAtlas.Main

namespace FormsAsCovers.Tests.Box
open GaussianFoundations.Laurent (Op)
open scoped Grand.Volume
open Grand Grand.Limit Global NumberField Filter FormsAsCovers.Tests.Cusp FormsAsCovers.Period.Local
open FormsAsCovers.Tests.Hecke (Good)
open FormsAsCovers.Boundary.Good (OnBoundary)
open FormsAsCovers.Graph (Pair graph PairPlaces pair Joined Realises tropical)
open FormsAsCovers.Period (total)
open FormsAsCovers.Tube (view)

variable {n N : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [Graph.IsGauss (Fld n)] (P : Type) [PairPlaces n P] (G : Good n N)

abbrev sharp : Set P := {p | (pair p).chain.z = 0}

noncomputable def first : P → ℝ := fun p => (pair p).det.zFin G.v * Graph.step G.v

noncomputable def second : P → ℝ := fun p => max ((pair p).chain.fieldMirror.fieldAnomaly G.b) 0

variable {P} {L : GaussianFoundations.Lin} [GaussianFoundations.World L] [Arith L] {J : Joined L n} (h : Realises P J.numbers (tropical n)) (two : 2 ≤ frank n)
include h two

theorem places : Hecke.Places (sharp P) (fun p => (pair p).chain) fun p => graph (pair p).det :=
  have c := PairPlaces.chains P
  ⟨⟨c.unit, c.bound⟩, two, fun p => c.fixed p, (·.2), fun p => h.mem p⟩

theorem lies_over : Over (sharp P) G pair (first P G) (second P G) := by
  have c := PairPlaces.chains P
  obtain ⟨u, m, e : first P G = _, iff⟩ := (areFibres_legs (x := pair) (P := P) ⟨c.unit, c.bound⟩).unit G.v
  have div {u} (m : u ∈ units P) : u ⊔ 0 ∈ (total P).Div := Space.sup_div (Space.mem_div (Divisors.unit_mem m)) (zero_mem _)
  refine ⟨e ▸ div m, div (u := fun p => (pair p).chain.fieldMirror.fieldAnomaly G.b) ?_, e ▸ le_sup_right, fun _ => le_max_right ..,
    funext fun p => (G.orders (places h two) p).1, rfl, fun {p} l => (iff p).2 (le_of_lt (by simpa [e] using l))⟩
  unfold Chain.fieldAnomaly
  simpa only [Chain.fieldMirror_G] using c.unit _

theorem exist : Stage.Exist (Op J.k.lin) P :=
  have unit (φ) : (fun p : P => (pair p).val φ) ∈ units P := add_mem ((PairPlaces.chains P).unit _) ((PairPlaces.dets P).unit _)
  Stage.exist (K := Op J.k.lin) h.computes (by omega) (fun u => ⟨fun m => (PairPlaces.exists_exponent m).imp fun _ e => (funext e).symm, fun ⟨φ, e⟩ => e ▸ unit φ⟩)
    fun s => by obtain ⟨E, a, b, f, X, -, -, c, d, -⟩ := J.variety s; exact ⟨E, a, b, f, X, c, d⟩

variable [NeZero N] (K : Charts (sharp P) (fun p => (pair p).chain) (fun p => graph (pair p).det) N) {σ : ℝ} {u : P → ℝ}
  {φ : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ} {α : Fin (frank n) → ℂ} (tame : IsTame N φ) (hα : RamanujanBound.Statement.HasSatake G.v φ α)
  {ψ : ℝ → ℂ} (l : LocallyLipschitz ψ) (s : ψ.support ⊆ Metric.closedBall σ (1 / 4))
include tame hα l s

theorem main (d : u ∈ (total P).Div) (on : OnBoundary (base (first P G) (second P G)) (fun p => view (pair p.1).chain 1) (u ∘ Subtype.val))
    {w : ℝ → ℝ} (lim : Tendsto w (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    ForLarge (Op J.k.lin) P fun X H => ∃ (A : Type) (_ : Ring A) (F : Filtration (X.space.onSet (sharp P)) (2 * frank n - 1 + 1) A),
      ∀ (R : Type) [Ring R] [Algebra ℚ R] [RamanujanBound.BigLength R], letI T := X.whole.sheaves H R; letI T' := F.sheaves (polarOn (sharp P) H) R
      ∃ ρ, Embeds Subtype.val T T' (first P G) ρ euler euler ∧
        letI t (M) := K.net.test T' (weight N φ ψ) (G.S (sharp P) fun p => (pair p).chain) euler (ρ (T.cone (second P G) (T.cone (first P G) M)))
        (∃ c, T.IsTest (fun _ => True) c t) ∧ (∀ ε > (0 : ℝ), ∀ M, T.Kills (u - ε • majorant) M → t M = 0) ∧ ∀ M, IsThick T w M → T.Kills u M → t M = 0 := by
  choose C pos trims using fun m => Cox.exists_trims (2 * frank n - 1 + 1) 0 m
  have p := places h two
  have o := lies_over G h two
  have unit (φ) : (fun p : P => (pair p).val φ) ∈ units P := add_mem ((PairPlaces.chains P).unit _) ((PairPlaces.dets P).unit _)
  refine ((areFibres_legs p.units).forLarge (K := Op J.k.lin) (U := J.Q ∘ fun p : P => (pair p).val)
    (by obtain ⟨s, ne, e⟩ := J.polytope; rw [e]; exact .sup' ne fun φ _ => .of_unit (unit φ))
    (by rw [sup_of_le_left fun _ => J.nonneg _, Stage.volume_eq h.computes (by omega) J.polytope]; exact div_pos J.big (by positivity))
    ((o.vanishes p (PairPlaces.dets P) K tame hα l s d on).and ((o.isTest p K tame l s).and 
      (((G.hasAngles p).prod_inr _).and ((thick d lim pos).prod_inl _))))).mono
      fun X H ⟨F, k⟩ => ⟨_, _, F, fun R _ _ _ => ?_⟩
  obtain ⟨⟨zero, test, angles, thick⟩, ρ, e⟩ := k R
  have loc {T T' ρ χ χ₀} (e : Embeds (Subtype.val : sharp P → P) T T' (first P G) ρ χ χ₀) : Local Subtype.val T T' (first P G ⊓ second P G) ρ :=
    have k {M} (l : T.LiesOn (first P G ⊓ second P G) M) : T.LiesOn (first P G) M := l.mono fun _ _ => min_le_left ..
    let r := e.restricts
    ⟨⟨r.div, fun e a c => r.ext e (k a) (k c), fun l => r.liesOn (k l), fun d l => r.twist d (k l)⟩, fun l => e.kills (k l), fun d l => e.cone d (k l),
      1, zero_le_one, fun _ l => by rw [e.mass (k l), one_mul]⟩
  replace test := test (loc (e G.v)) (Cox.isTest_chi _ (F.regular _) _)
  replace zero := zero (loc (e G.v)) (angles _ (F.regular _) R rfl) (Cox.isTest_chi _ (F.regular _) _)
  exact ⟨ρ, e G.v, test, zero, thick (fun m => trims m _ (X.whole.regular H) R) test.choose_spec zero⟩

end FormsAsCovers.Tests.Box

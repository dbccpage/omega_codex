import Gln.GaussianModel.RankTwo.Multipliers.Jets.FatPointExistence
import Gln.GaussianModel.RankTwo.FatPointMass.Statements

noncomputable section
namespace RankTwoForms.Diagonals
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology

variable {K : Ground} (O : Origin K) (B : Ball) (u : ℕ → ℕ) {X P : ℕ → Sys (Fun K.k)}

structure IsBoundedRankRational (P : ℕ → Sys (Fun K.k)) : Prop where
  rational : (K.scaled u).Rational P
  size : ∃ C : ℝ, ∀ᶠ n in hyperfilter ℕ, (P n).size ≤ C * (P n).rank

structure PlainSystemWithSites (K : Ground) (u : ℕ → ℕ) where
  (X P : ℕ → Sys (Fun K.k))
  R : ℕ → Set Site
  line : (K.scaled u).Line X
  slim : IsBoundedRankRational u P
  countable (n) : (R n).Countable

def fatPointFilter : Filter (MovingFatPoint₂ O B u) := countableGenerate <| .range fun d : PlainSystemWithSites K u =>
  {T | T.Line d.X ∧ T.Serves (d.X * d.P) ∧ ∀ n, Disjoint (T.probe n).sites (d.R n)}

instance : CountableInterFilter (fatPointFilter O B u) := inferInstanceAs (CountableInterFilter (countableGenerate _))

variable {O B u}

theorem IsBoundedRankRational.one : IsBoundedRankRational (K := K) u 1 := ⟨.one, 1, by simp⟩

theorem IsBoundedRankRational.mul (x : IsBoundedRankRational u X) (p : IsBoundedRankRational u P) : IsBoundedRankRational u (X * P) := by
  obtain ⟨C, c⟩ := x.size
  obtain ⟨D, d⟩ := p.size
  refine ⟨x.1.mul p.1, C * D, ?_⟩
  filter_upwards [c, d] with n c d
  simpa [mul_mul_mul_comm] using mul_le_mul c d (rk_nonneg _) ((rk_nonneg _).trans c)

theorem PlainSystemWithSites.eventually_line_serves_disjoint (d : PlainSystemWithSites K u) : ∀ᶠ T in fatPointFilter O B u, T.Line d.X ∧ T.Serves (d.X * d.P) ∧ ∀ n, Disjoint (T.probe n).sites (d.R n) :=
  CountableGenerateSets.basic ⟨d, rfl⟩

theorem fatPointFilter_line (x : (K.scaled u).Line X) : ∀ᶠ T in fatPointFilter O B u, T.Line X := (PlainSystemWithSites.eventually_line_serves_disjoint ⟨X, 1, fun _ => ∅, x, .one, by simp⟩).mono fun _ h => h.1

theorem fatPointFilter_serves (x : (K.scaled u).Line X) (p : IsBoundedRankRational u P) : ∀ᶠ T in fatPointFilter O B u, T.Serves (X * P) :=
  (PlainSystemWithSites.eventually_line_serves_disjoint ⟨X, P, fun _ => ∅, x, p, by simp⟩).mono fun _ h => h.2.1

theorem fatPointFilter_off {R : ℕ → Set Site} (c : ∀ n, (R n).Countable) : ∀ᶠ T in fatPointFilter O B u, ∀ n, Disjoint (T.probe n).sites (R n) :=
  (PlainSystemWithSites.eventually_line_serves_disjoint ⟨1, 1, R, .one, .one, c⟩).mono fun _ h => h.2.2

theorem fatPointFilter_neBot (h : O.Small B) (t : Tendsto u (hyperfilter ℕ) atTop) : (fatPointFilter O B u).NeBot := forall_mem_nonempty_iff_neBot.1 fun s m => by
  obtain ⟨S, sub, c, le⟩ := mem_countableGenerate_iff.1 m
  have := c.to_subtype
  choose d e using fun x : S => sub x.2
  obtain ⟨T, k⟩ := h.exists_movingFatPoint t (fun j => (d j).line) (fun j => (d j).slim.1) fun j => (d j).slim.2
  choose g off using fun n => Site.exists_disjoint (T.probe n).countable (Set.countable_iUnion fun j => (d j).countable n)
  refine ⟨T.copy g, le fun x m => (e ⟨x, m⟩).subset ⟨(k _).1.copy g, (k _).2.copy g, fun n => ?_⟩⟩
  exact (Set.disjoint_iUnion_left.1 (off n) _).symm

variable {Ω : Lin} [Tensor Ω] [Complete Ω] (S : GenericSurface Ω)

abbrev ground : Ground := ⟨_, S.surf⟩

variable {S} in
abbrev origin (m : S.HasMass) : Origin (ground S) := ⟨Ω, S, m, .id _, .refl _⟩

def zoom (s : ℝ) : SitedFieldEmbedding Ω (Fun (ground S).k) := S.toFun.comp (S.act (.of s s))

end RankTwoForms.Diagonals

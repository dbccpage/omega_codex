import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankComparison.RegularityTransfer

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Compare

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Diagonal Diagonal.PartialClassEmbedding
open scoped ENNReal NNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

variable {P : Type} [Divisors P] {d : ℕ} (X : Summit.Model P d)

def oddConst : X.k →+* X.self.Ring := .pi fun _ => (UltraPower.diag late).toRingHom.comp (.comp od (emb X.k X.F).toRingHom)

def evenRing : X.self.Ring →+* X.self.Ring := RingHom.compLeft ev ℕ

structure Twister where
  ring : X.self.Ring →+* X.self.Ring
  fn : X.self.Fn →+* X.self.Fn
  comm (s) : X.self.fn (ring s) = fn (X.self.fn s)
  mem {D s} : s ∈ X.self.all.sec D → ring s ∈ X.self.all.sec D
  const (c) : ring (X.self.const c) = X.self.const (ev <| c ·)
  smul (g : 𝔖) (s) : ring (g • s) = TestsBoundedBy.spare g • ring s
  flag : ∃ (n : ℕ) (e : ℕ → X.k), IsFlag n e ∧ ∀ i s, oddConst X (e (i + 1)) * (ring s - evenRing X s) * (1 - oddConst X (e i)) = 0

variable {X}

theorem ev_mk {F : Type} [OpField F] (s : ℕ → F) : ev (UltraPower.mk late s) = .mk late (ev <| s ·) := move_mk TestsBoundedBy.even s

theorem smul_move {α : Type} [MulAction 𝔖 α] [Nominal α] {J J' : Site ↪ Site} {g h : 𝔖} (e : ∀ s, g (J s) = J' (h s)) (x : α) : g • QuaternionForms.move J x = QuaternionForms.move J' (h • x) := by
  obtain ⟨T, -, c, l⟩ := (Nominal.lies x).exists_countable
  obtain ⟨⟨a, p⟩, b, q⟩ := And.intro (Site.exists_extend c J.injective.injOn) (Site.exists_extend (c.image h) J'.injective.injOn)
  rw [move_eq J l p, move_eq J' (l.image h) q, smul_smul, smul_smul, ← move_eq (g := g * a) (J.trans g.toEmbedding) l fun t i => congrArg g (p t i),
    move_eq (g := b * h) _ l fun t i => (q _ ⟨t, i, rfl⟩).trans (e t).symm]

theorem spare_ev {F : Type} [OpField F] (g : 𝔖) (x : F) : TestsBoundedBy.spare g • ev x = ev (g • x) := smul_move (by simp) x

theorem smul_od_eq {F : Type} [OpField F] (g : 𝔖) (x : F) : TestsBoundedBy.spare g • od x = od x := (smul_move (h := 1) (by simp) x).trans (congrArg od (one_smul ..))

theorem fn_even (s) : X.self.fn (evenRing X s) = ev (X.self.fn s) := (ev_mk s).symm

theorem fn_odd (c) : X.self.fn (oddConst X c) = od (emb X.self.C X.self.Fn (mk₂ fun _ => c)) := (move_mk₂ TestsBoundedBy.odd fun _ => emb X.k X.F c).symm.trans (congrArg od (emb_mk₂ _).symm)

theorem odd_mem {H : (convex P).Convex} (z) (a : Deg H) : oddConst X z ∈ X.self.all.sec ↑(a - a) :=
  Set.mem_of_eq_of_mem (funext fun _ => (congrArg (UltraPower.diag late) (op_move (emb X.k X.F) ..).symm).trans (UltraPower.map_mk ..).symm)
    (Model.Over.const_mem_sub (Y := X.self) (fun _ => .diag late (od z)) a)

theorem commute_odd (z s) : Commute (oddConst X z) (evenRing X s) := funext fun n =>
  (congrArg (Commute · (ev (s n))) (op_move (UltraPower.diag late) TestsBoundedBy.odd (emb X.k X.F z))).mpr (commute_evenEmbedding_oddEmbedding ..).symm

theorem Twister.isTwist (θ : Twister X) : IsTwist θ.fn := by
  obtain ⟨n, e, flag, tri⟩ := θ.flag
  exact ⟨fun _ _ ⟨s, m, e⟩ => ⟨_, θ.mem m, e ▸ θ.comm s⟩, n, _, flag.map (mk₂.comp (Pi.constRingHom ..)), fun i => (UltraPower.mk_surjective late).forall.2 fun s => by
    simpa only [map_mul, map_sub, map_one, map_zero, fn_odd, fn_even, θ.comm] using! congrArg X.self.fn (tri i s)⟩

end FormsAsCovers.Summit.Robustness.Compare

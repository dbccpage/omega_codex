import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Limit.Forests

noncomputable section

namespace SteinbergRankThree.Picard.RescaledFrameLimit.Scales

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Lam Filter Topology Function Modules

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {𝒰 : Ultrafilter ℕ} {Ω : Lin} [Tensor Ω] [Complete Ω] {P ι : Type}
  [MulAction 𝔾 P] {S : Surface Ω 𝔾 P} {v : S.Var} [Fintype ι] [DecidableEq ι] {B h : ℕ} {τ : RescaledFrameLimit K 𝒰 v} (𝒮 : τ.Scales ι B) {l μ ν ξ : admissible ι}
  {r : ℕ+} {f g : Scalars σ ι} {s : ℝ}

section

variable (m : f ∈ (cox σ ι).sec l) (a : Inside B μ r) (b : Inside B ν r) (e : ν = μ + l)
include m a b e

theorem maps_of_add (s n) : (𝒮.term μ r s n).Maps (𝒮.term ν r s n) (f (τ.step s r n)) := .of_isSect (m _) <|
  ((𝒮.holds b s n).same.mul (.refl _)).trans <| .trans (by rw [mul_assoc, mul_assoc, ← Line.add_cocycle, ← Line.add_cocycle, add_zero, e]; rfl)
    ((𝒮.holds a s n).same.mul (.refl (l.1.cocycle (τ.step s r n)))).symm

theorem isSection_of_add (s) : (𝒮.sheaves s).IsSection (𝒮.line μ r) (𝒮.line ν r) (𝒮.op μ ν r f s) := by
  have k := 𝒮.maps_of_add m a b e s
  refine ⟨τ.const_map _, τ.on_map fun n => ?_, fun i => ((𝒮.win s).lim _ i).isLocal ((𝒮.win s).lim _ i) (fun n => (k n).image_le _ i)
    fun n => (k n).image_K_le i, τ.map_mem fun n => (k n).image_sub_le ((IsMetric.pi fun _ => isMetric_metric _).1.mul (μ.1.isNef _).1) fun R g => ?_⟩
  · simpa only [Window.roots_sites] using! Roots.At.on_op (A := 𝒮.term μ r s n) (B := 𝒮.term ν r s n) (k n).1
  filter_upwards [(m (τ.step s r n)).le R g] with i h z o
  simp only [Line.zero_ω, one_pow, mul_one] at h
  simp only [Pi.mul_apply, Line.weight, e, AddSubmonoid.coe_add, Line.add_ω, mul_pow]
  grw [h z o, mul_comm, mul_assoc]

end

variable {x : Fin h → Scalars σ ι} (net : (cox σ ι).IsNet l x) {d : ℕ → admissible ι} (e : ∀ a ≤ h, d a = ν + (a + 1) • l)
  (inside : ∀ a ≤ h, Inside B (d a) r)
include net e inside

theorem isComplex (s) : (𝒮.sheaves s).IsComplex (fun a => 𝒮.line (d a) r) fun a c => 𝒮.op (d a) (d (a + 1)) r (x c) s := by
  have m := (cox σ ι).net_mem net
  have succ {a} (o : a < h) : d (a + 1) = d a + l := by rw [e _ o, e _ o.le, succ_nsmul, add_assoc]
  refine ⟨fun c o => 𝒮.isSection_of_add (m c) (inside _ o.le) (inside _ o) (succ o) s, fun {a _} c c' o _ => ?_⟩
  replace o := Nat.lt_of_succ_lt o
  have k c := 𝒮.maps_of_add (m c) (inside _ o.le) (inside _ o) (succ o) s
  change (τ.map _).comp (τ.map _) _ = (τ.map _).comp (τ.map _) _
  simp only [← map_comp]; congr 2; funext n
  change Bop.val (_ * _) = Bop.val (_ * _)
  rw [(k c' n).op_mul (k c n).1, (k c n).op_mul (k c' n).1, mul_comm]

variable [Nonempty ι]

theorem exact_line (s) : Exact (fun a c => 𝒮.op (d a) (d (a + 1)) r (x c) s) (fun a => (𝒮.line (d a) r).space s) (fun _ => ⊥) 0 := by
  let F : Hanging ι Empty := ⟨nofun, nofun, nofun, nofun⟩
  have f n : F.Fits ((𝒮.win s).roots n) (τ.extra s n) Empty.elim Empty.elim :=
    ⟨nofun, nofun, nofun, nofun, nofun, nofun, by simpa [Hanging.load] using τ.extra_pos (ι := ι) s n, nofun⟩
  simpa [Hanging.diagonalSum₂, op] using τ.exact fun n => (f n).exact_net (net.2 _) (τ.step s r n).2 (ν := ν) (fun a o => congrArg Subtype.val (e a o))
    fun a o => 𝒮.holds (inside a o) s n

theorem isRegular {β} (light : τ.Light 1 β) :
    IsRegular τ.limitLeafFamily β 𝒮.sheaves (fun a => 𝒮.line (d a) r) fun s a c => 𝒮.op (d a) (d (a + 1)) r (x c) s := by
  refine ⟨fun _ => 𝒮.isComplex net e inside _, fun J => ⟨τ.room, _, eventually_all.2 fun i => τ.thin_light (J i),
    (eventually_ge_atTop 1).mono fun s one b u k long => ?_⟩⟩
  obtain ⟨c, h⟩ := 𝒮.exists_limForest light one u
  refine ⟨?_, fun i j o => h.exact_leaf long (inside _ o) i j⟩
  simp only [h.forest, h.ties]
  exact τ.exact fun n => (h.suits n).exact_net (h.long long n) (net.2 _) (τ.step s r n).2 (ν := ν) (fun a o => congrArg Subtype.val (e a o))
    fun a o => 𝒮.holds (inside a o) s n

omit inside in
theorem _root_.SteinbergRankThree.Picard.RescaledFrameLimit.Light.isRegular {β} (light : τ.Light 1 β) (broad : ∀ a ≤ h, Frac.Broad (d a, r)) : ∀ᶠ D in atTop,
    IsRegular τ.limitLeafFamily β ((τ.windows ι).sheaves D) (d ·, r) fun s a c => (τ.scales ι (Frac.bound D)).op (d a) (d (a + 1)) r (x c) s := by
  filter_upwards [(Set.finite_Iic h).eventually_all.2 fun a _ => eventually_ge_atTop ({(d a, r)} : Finset _)] with D m
  obtain ⟨a, b⟩ := (τ.scales ι _).isRegular net e (fun a o => (broad a o).inside (Finset.singleton_subset_iff.1 (m a o))) light
  exact ⟨fun s => ⟨fun c o => { (a s).isSection c o with }, (a s).comm⟩,
    fun J => (b J).imp fun _ => .imp fun _ => .imp_right (·.mono fun _ h b u k l => { h b { u with } k l with })⟩

end SteinbergRankThree.Picard.RescaledFrameLimit.Scales

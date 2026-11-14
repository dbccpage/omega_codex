# S4 parts and equipment

Use one **Raspberry Pi Pico 2, non-wireless, with fitted 40-pin headers**, plus
four **Texas Instruments SN74HC86N PDIP-14** XOR ICs. The laptop is the host.
No Arduino, full Raspberry Pi computer, FPGA or inductor is needed.

This is a purchasing specification with allowances, not a checked-out cart.
Nothing has been ordered. Prices and delivered stock must be checked when
ordering; keep the complete delivered basket at or below **US$300**.

| Quantity | Exact requirement | Allowance USD |
|---:|---|---:|
| 1 + 1 | Pico 2 with fitted headers; USB-A or USB-C to Micro-B **data** cable matching the laptop | 15 |
| 6 | TI SN74HC86N, PDIP-14; four used and two spare | 12 |
| 2 + kit | Full-size 830-point solderless breadboards; male/male jumpers and 22 AWG solid hookup wire | 22 |
| Kit | Passives, switch and jumper listed below | 12 |
| 1 | Olimex DIGITAL-MULTIMETER 9205, probes and a separate 9 V battery; DC voltage and audible continuity | 22 |
| 1 | Basic USB logic analyser explicitly compatible with **3.3 V** signals, eight channels, leads/clips and host software | 20 |
| Kit | Temperature-controlled soldering iron, stand, solder, eye protection, flush cutters and perfboard; optional until breadboard acceptance | 45 |
| 1 | USB voltage/current meter and matching connectors; coarse whole-board readings only | 12 |
| | **Equipment subtotal** | **160** |
| | Shipping, tax, replacements and contingency | **60** |
| | **Planned total** | **220** |
| | Unallocated inside the $300 cap | **80** |

The passive/connection kit must contain:

- Six 100 nF ceramic capacitors, rated at least 10 V: four local decouplers
  and two spares.
- One 10 µF electrolytic capacitor, at least 6.3 V (16 V is suitable).
- At least nine 10 kΩ resistors, 1/4 W, plus spares: one pulldown on every
  logical input net.
- One SPDT ON-ON **break-before-make** switch suitable for breadboard wiring.
- One three-pin 2.54 mm header and **one** two-position shunt for J1.
- Labels or tape for U1–U4 and signal names. A spare LED and 1 kΩ resistor
  are optional; this firmware does not implement the original optional
  GP19 status LED, so leave that connection absent.

The [Pico 2 manufacturer page](https://www.raspberrypi.com/products/raspberry-pi-pico-2/)
lists the controller starting at $5; headers, cable and reseller costs are
additional. The [TI part page](https://www.ti.com/product/SN74HC86/part-details/SN74HC86N)
and [datasheet](https://www.ti.com/lit/ds/symlink/sn74hc86.pdf) identify the exact
through-hole package and 2–6 V supply range. S4 uses **3.3 V**. Manufacturer
pages were inspected on 2026-11-14; TI's direct store showed no stock.
Use a traceable electronics distributor and verify the delivered suffix,
package and pinout. Do not silently substitute HCT, an SMD package, or a
different controller revision.

Two breadboards avoid cramped wiring and leave room for the Pico. Check
whether their supply rails are split and join the sections explicitly.
No standalone bench power supply is required: the Pico's 3V3 OUT supplies the
small logic circuit. Do not connect the logic rail to USB VBUS.

The analyser and USB meter support debugging, not nanosecond propagation or
per-gate energy claims. A scope is not in this budget. Soldering is deferred
until the breadboard passes; buying that kit can also wait.

## Buy first: $83 allowance before shipping/tax

Buy only the first five table rows for the first bench session. The analyser,
soldering kit and USB meter can wait. The $83 essentials plus the full $60
contingency reserve is $143; adding the remaining $77 equipment later gives
the same $220 planned total, leaving $80 inside the cap. These are allowances,
not a delivered quotation.

Listings inspected on 2026-11-14:

- [PiShop US Pico 2 with Header, SC1632 / SKU 3061](https://www.pishop.us/product/raspberry-pi-pico-2-with-header/):
  $6.00, shown in stock. Add a Micro-B **data** cable suitable for the laptop.
- [DigiKey TI SN74HC86N, 296-8375-5-ND](https://www.digikey.com/en/products/detail/texas-instruments/SN74HC86N/376842):
  $1.13 each at the single-unit tier; six cost $6.78 before fees, shown in stock.
- [Adafruit 830-point breadboard, #239](https://www.adafruit.com/product/239):
  $5.95 each; two cost $11.90 before fees. Add male/male jumpers and solid wire.
- [DigiKey Olimex DIGITAL-MULTIMETER 9205](https://www.digikey.com/en/products/detail/olimex-ltd/DIGITAL-MULTIMETER-9205/22078305):
  $17.47, shown in stock, test leads included. The
  [manufacturer specifies a buzzer and a separate 9 V battery](https://www.olimex.com/Products/Tools/Meters/DIGITAL-MULTIMETER-9205/).
  Include the battery in the $22 meter allowance.

Passives and connectors must meet the quantities/specifications above; ordinary
through-hole components suffice. Stock, tariffs, tax and delivery can change.
Inspect the final basket total and delivery dates before paying. Nothing has
been ordered or added to a cart by this review.
